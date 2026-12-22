# EPFL `sqrt` and `hyp`: exact verification of two low-depth LUT-6 circuits

This repository accompanies two proposed entries for the 2027 EPFL LUT-6 **depth** table.

| Circuit | Levels | LUT-6 | Computes |
|---|---:|---:|---|
| `sqrt_depth_2027.blif` | 32 | 153,537 | floor(sqrt(a)), 128-bit input |
| `hyp_depth_2027.blif` | 59 | 284,801 | floor(sqrt((a² + b²) mod 2^256)), two 128-bit inputs |

Both are proved equivalent to the original benchmark netlists `arithmetic/sqrt.blif` and `arithmetic/hyp.blif` (upstream commit `82d8cc6`).

## Reproduce

Python 3.8 or later on Linux or macOS. The official-netlist proofs also need a SAT solver package: `pip install python-sat`.

```sh
./verify.sh                 # full replay, about ten minutes on one core
./verify.sh --no-official   # standard library only, about four minutes: circuits proved, official netlists not
./verify.sh --fast          # hashes and structure only
```

A complete replay prints `OVERALL: VERIFIED` and exits 0. The two partial modes print `OVERALL: INCOMPLETE` and exit 2. To check files from a benchmark
checkout directly:

```sh
python3 check_circuit.py sqrt sqrt_depth_2027.blif certificates/sqrt_certificate.json.gz
python3 check_circuit.py hyp  hyp_depth_2027.blif  certificates/hyp_certificate.json.gz
python3 check_official.py sqrt arithmetic/sqrt.blif
python3 check_official.py hyp  arithmetic/hyp.blif
```

## What is proved

**Submitted circuit = function** (`check_circuit.py`). The certificate names groups of signals and says what each is meant to compute. The checker:

1. matches every LUT in the BLIF to the certified netlist, and binds the proved outputs to the named output pins;
2. checks each compressor, Booth, product and adder LUT exhaustively on its own inputs;
3. reads the coefficient tables back out of the LUTs, and bounds polynomial minus square root over every reachable table entry in exact integers;
4. recomputes all truncation error in exact rationals, which shows that the rounded candidate is the root or one too large;
5. proves that the exact comparison selects the right one, and that the normalising and final shifts are correct for every shift amount.

**Official netlist = function** (`check_official.py`). No certificate is used.

1. For `hyp`, the sum bits are rewritten into input products by exact identities (sum + 2 carry = inputs, plus exact polynomials for simplified edge cells).
   The result is exactly the partial products of a² + b² modulo 2^256.
2. The square-root logic is an array of restoring rows. Internal signals are proved equal to a restoring square root in topological order by SAT. The one
   fact supplied to the solver, that a remainder never exceeds twice the partial root, is proved in the file header.

Together these give equivalence between each submitted circuit and its original for every input.

## Negative tests

`verify.sh` requires the circuit checker to reject exchanged output pins and one consistently planted fault in each circuit, and the official-netlist checker to
reject exchanged outputs. `test_attacks.py`, run separately, tries seventeen kinds of malformed or hostile input.

Earlier versions of the checker had three real gaps: a stray carry term, exchanged output pins, and a one-sided error bound for Booth rows whose sign bit is
also discarded. Reviews by other AI agents found the second and third. All three are fixed and tested. The third touched 29 rows of the `hyp` certificate; with the
corrected bound the same certificate still passes with the same margins. The circuits never changed.

## Limits

- Berkeley ABC `cec` between the official `sqrt` and this one did not finish within 25 minutes. It was not tried for `hyp`. The proof here does not use ABC.
- The trusted base is the two checkers, Python, SHA-256 and, for the official netlists, the SAT solver. Glucose 4 (default) and MiniSat 2.2 were both run
  and agree. No solver proof log is checked.
- Two algebraic identities behind the Booth rows are derived for every width in comments in `check_circuit.py`, and replayed exhaustively at small widths.
- No claim is made about area, routing, timing, optimality, or acceptance by the EPFL organisers.

## Author and licence

Author: John Tripodo, independent researcher. Claude (Anthropic) assisted with circuit construction, verification code, checking and documentation. John
directed the work and is responsible for it. Other AI agents audited both checkers. MIT licence, see `LICENSE`. The two official netlists in `official/` are
unmodified copies from `lsils/benchmarks`, under the notice in `licenses/epfl_benchmarks_mit.txt`.
