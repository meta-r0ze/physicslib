"""Numerical look, not a proof: one square with whole units on its four links (E8Action.WholeRate), beside the rule of E8Action.TickLight.

The state is an amplitude on the phase B around the square. Each tick: the price q n^2/2 on each of the four links, then the factor exp(i (g/q) cos B).
Prints the mean phase and the mean rate q n, and the same two from the rule with real numbers.
"""
import numpy as np

alpha = 1 / (43 * np.pi + 2 - 1 / 167 - 2 / 43)  # the leading terms of E8Substrate.geometricIndex
q, g = 4 * np.pi * alpha / 3**.5, 1 / 3
print(f"unit q = {q:.5f}, 1/sqrt(weights) = {(q * q / g)**.5:.5f}, 4 pi alpha = {4 * np.pi * alpha:.5f}")
N = 512
n = np.fft.fftfreq(N, 1 / N)
B = 2 * np.pi * np.arange(N) / N
psi = np.exp(-np.angle(np.exp(1j * (B - .3)))**2 / (4 * .17**2)).astype(complex)
psi /= np.linalg.norm(psi)
phase, rate = .3, 0.
print("tick   mean phase  real rule   mean rate  real rule   size")
for t in range(1, 13):
    psi = np.fft.ifft(np.fft.fft(psi) * np.exp(-2j * q * n**2)) * np.exp(1j * g / q * np.cos(B))
    phase += 4 * rate
    rate -= g * np.sin(phase)
    w = abs(np.fft.fft(psi))**2
    print(f"{t:4d}  {np.angle((abs(psi)**2 * np.exp(1j * B)).sum()):10.3f} {phase:10.3f}  {q * (w * n).sum() / w.sum():10.3f} {rate:10.3f}   {np.linalg.norm(psi):.6f}")
