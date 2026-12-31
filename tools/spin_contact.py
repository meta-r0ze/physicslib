"""The price of two quarks with spins alike, from the hop and the links (E8Transitions/SpinWrite.lean).

    python3 tools/spin_contact.py 6          # gap of the nucleon and the Delta
    python3 tools/spin_contact.py 6 --only   # price of a pair alone

Both quarks at one place, a weak field with no colour of its own that follows at once.
One hop of light in a tick. The masses are test arguments."""
import sys,pathlib
import numpy as np
tools=pathlib.Path(__file__).resolve().parent
sys.path.insert(0,str(tools))
import silent_light as L
N=int(sys.argv[1])
t=1/(4*np.sqrt(2))
P=L.P
x=np.indices((N,)*3).reshape(3,-1).T
p=2*np.pi*x@L.B/N
u=p@P.T
T=[]
for q in p:
    C=L.curl(q)*np.exp(0.5j*(q@P.T))
    T.append(np.linalg.pinv(C.conj().T@C,rcond=1e-10,hermitian=True))
T=np.array(T)
def contact(m):
    v=2*np.sin(u)@L.rh
    w=m+2*(1-np.cos(u)).sum(1)
    E=np.sqrt((v*v).sum(1)+w*w)
    a=np.sqrt((E+w)/(2*E))
    b=v/np.sqrt(2*E*(E+w))[:,None]
    # Verify the Pauli extraction against the repo's directed links.
    def spinor(i):
        return np.vstack([a[i]*L.s0,sum(d*z for d,z in zip(b[i],[L.X,L.Y,L.Z]))])
    R=np.zeros((3,3))
    for Q,q,K in zip(x,p,T):
        j=np.ravel_multi_index(((x+Q)%N).T,(N,)*3)
        c=u+q@P.T/2
        # U(p)=(a I, sigma.b); imaginary Pauli coefficient of V1.
        D=np.cross(L.rh[None,:,:],(a[j,None]*b-a[:,None]*b[j])[:,None,:])
        F=np.cross(b[j],b)
        J=-2*t*(np.cos(c)[:,:,None]*D-np.sin(c)[:,:,None]*F[:,None,:]).mean(0)
        if np.array_equal(Q,[1,0,1]):
            for h in range(6):
                e=np.eye(6)[h]*np.exp(0.5j*(P[h]@q))
                M=sum(spinor(j[i]).conj().T@L.V1(p[i],q,e,1)@spinor(i)
                      for i in range(len(x)))*t/len(x)
                for l,z in enumerate([L.X,L.Y,L.Z]):
                    assert abs(np.trace(M@z)/2-1j*J[h,l])<1e-10
        R+=(J.T@K@J).real/len(x)
    r=np.trace(R)/3
    assert np.max(abs(R-r*np.eye(3)))<1e-10
    # inverse static stiffness = (2/B) K, B=1 (E8Action.CoupledStep.stiffness). triplet minus singlet = 4.
    return 2*(2/3)*4*r
if "--only" in sys.argv:
    print(N,contact(0.1))
    sys.exit()
src=(tools/'three_quarks.py').read_text()
assert 'for k in [0,np.pi,3*np.pi]:' in src
src=src.replace('for k in [0,np.pi,3*np.pi]:','for k in [0,contact(m)]:').replace('round(k/np.pi)','k').replace('for m in [0.,0.1]:','for m in [0.01,0.1,1.]:')
sys.argv=['three_quarks.py',str(N)]
exec(compile(src,'three_quarks.py','exec'),dict(contact=contact))
