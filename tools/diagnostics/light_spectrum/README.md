# Light-spectrum diagnostics

These inverse fits, carrier-ratio and conditional Koide comparisons are
diagnostics, not e8p predictions. They read the proved KA invariants through
`ParticleSubstrate.Values` and the frozen experimental references from e8p.
No fitted rate or inferred value is inserted into src or the e8p catalogue.

From the repository root, with the imported Lean caches available:

```sh
./build.sh lean tools/diagnostics/light_spectrum/LightSpectrumInput.lean > /tmp/light-spectrum-input.log
python3 tools/diagnostics/light_spectrum/light_spectrum_comparison.py /tmp/light-spectrum-input.log
python3 tools/diagnostics/light_spectrum/carrier_ratio_comparison.py --input /tmp/light-spectrum-input.log --output /tmp/CarrierRatioComparison.md
```

The optional fast export helper copies the exact current LightSpectrum source,
the Values export section (including its degree proof), and the input exporter
into a temporary file. It runs only `build.sh lean`, records source hashes and
writes no OLeans. It avoids unrelated node-machine cache dependencies:

```sh
python3 tools/diagnostics/light_spectrum/export_light_spectrum.py --output /tmp/light-values.log
```

The Python tools check exact interpolation, held-out samples and rational root
brackets. Printed solver digits are not measurement precision or proof of a
unique inverse fit. Physical branch, orientation and normalization remain inputs.

- [Light-spectrum comparison](LightSpectrumComparison.md): both orientations,
  reciprocal forward branches and the conditional shared-flip check.
- [Carrier-ratio comparison](CarrierRatioComparison.md): Koide projection and
  the two-scale robustness diagnostic.
- [Common-scale benchmark](mz_running_benchmark.json): published Full-SM M_Z
  values and provenance. Its older input vintage is stated explicitly.

Koide requires the GenerationRecord and mass-identification premises (the EP Koide modules were retired; git history).
An inverse tau/mu fit is not an independent mass prediction. The reporter in
[tools/e8p](../../e8p/README.md) only reads Values and makes forward comparisons.
