# Abstract model of capability monotonicity in CHERI ISAs

This repository contains a formal model capturing the essential security
property of CHERI instruction-set architectures:  reachable capability
monotonicity.  The model defines a small number of instruction-local properties
that imply the whole-ISA monotonicity property.  This model was used to verify
reachable capability monotonicity for the Morello ISA, a CHERI-enabled
prototype Arm architecture, but the model should also apply to other CHERI
ISAs.

The model, the monotonicity proof, and the instantiation for Morello are
described in the paper (available as PDF [here][morello-formal-paper]):

Verified Security for the Morello Capability-enhanced Prototype Arm Architecture.
Thomas Bauereiss, Brian Campbell, Thomas Sewell, Alasdair Armstrong, Lawrence
Esswood, Ian Stark, Graeme Barnes, Robert N. M. Watson, and Peter Sewell.
In ESOP 2022.

## Structure

The [`model/lem`](model/lem) directory contains the definitions of the
instruction-local properties, written in the [Lem][lem] language.

The [`Properties.thy`](model/isabelle/Properties.thy) file in the
[`model/isabelle`](model/isabelle) directory contains the monotonicity proof
for any ISA satisfying the instruction-local properties, mechanised in the
[Isabelle](https://isabelle.in.tum.de/) interactive theorem prover.

The other files in the [`model/isabelle`](model/isabelle) directory contain
proof infrastructure for verifying the instruction-local properties for a
concrete ISA, and the [`tools`](tools) directory contains a Sail plugin for
automatically generating helper lemmas about the bulk of an ISA specification
written in the [Sail][sail] language.

Run `make` in the top-level directory of this repository to build the lemma
generation plugin and translate the Lem files of the model into Isabelle
theories.  The plugin must be built against the libsail of the Sail
installation that loads it (`make SAIL_DIR=<sail checkout>`).  It adds a target
`--gen-lemmas` to Sail, which runs the same rewrites as the Lem backend, so it
should be invoked with the same files and options as the Lem generation of the
model, plus `--gen-lemmas-config <arch.json>` (the architecture description),
`--gen-lemmas-output-dir <dir>` and, optionally, `--gen-lemmas-isa-thy
<theory>` (the Isabelle theory generated for the model, from which the Isabelle
names of functions and their arguments are read).

See the [Morello instantiation][sail-morello-proofs] of the model for an
example of how all these are used.

## Dependencies

* [Isabelle2026](https://isabelle.in.tum.de/)
* [Lem][lem]
* [Sail][sail] 0.20.3 or later (using version 2 of its concurrency interface)
* [Yojson](https://github.com/ocaml-community/yojson) (for the plugin)

## Licence

The files in this repository are distributed under the BSD 2-clause licence in
[`LICENCE`](LICENCE).

[sail]: https://github.com/rems-project/sail
[lem]: https://github.com/rems-project/lem
[sail-morello-proofs]: https://github.com/CTSRD-CHERI/sail-morello-proofs
[morello-formal-paper]: https://www.cl.cam.ac.uk/~pes20/morello-proofs-esop2022.pdf
