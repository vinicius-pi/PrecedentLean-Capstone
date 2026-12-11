# PrecedentLean-Capstone

This standalone Lean 4.35.0 development studies a ruling that must be legal under every live reading of earlier decisions. A factor has a side and a natural-number identifier. A ruling cites at least one factor supporting its outcome. Opposite decisions conflict when each ratio is contained in the other decision's facts on that ratio's side. Legal play requires consistency after adding the new ruling. A historical filing in a chronological witness has facts on both sides and was decided at width one when it arrived.

## Six compared statements

| Declaration in the Capstone namespace | Content |
|---|---|
| `uniform_deletion_discontinuity` | For every positive n, a single public filing admits individual width-one rulings across n readings. The common minimum width is n with the key retained and one with that same key deleted everywhere. |
| `shared_restoration_upper_bound` | Given an actual edited ruling, a finite unedited ruling exists precisely when every active adverse gap is nonempty. Appending citations to its original ratio suffices within width k + qm, where q counts readings and m bounds deletions. |
| `shared_restoration_sharp_frontier` | For all positive q and k and all m, a single chronological family realizes the exact threshold k + q(m − d) simultaneously for all budgets d ≤ m. |
| `shared_pro_facts_collapse` | Given a common ruling of width at most k after at most m eligible shared deletions, agreement on pro-side facts at each key and the existence of a finite-width unedited common ruling imply that unedited width k + m suffices, independently of q. |
| `undeletable_key_obstructs_greedy` | The two factors have active singleton gaps at one and two keys respectively. Choosing the more frequent factor leaves an ineligible key uncovered at every deletion budget. Choosing the other factor yields a legal two-key repair. |
| `probe_information_commitment_inversion` | After every legal width-one reply to the identifying filing, no strategy guarantees plaintiff capture for any subsequent cap, finite horizon or probe pool. Every legal width-one reply to the blind filing preserves both readings and allows a guaranteed win in one further round. The blind strategy therefore guarantees capture within two rounds against every legal reply. |

The sharp lower bounds are attained by histories built from legal width-one rulings whose union is consistent. In the probe game an observed ruling also enters the docket as precedent, so learning which reading is correct can remove a strategic guarantee.

The challenge contains the legal definitions and the six independent statements. The solution implements the same vocabulary in `Capstone/Model.lean`. The cardinality calculation in `SharpFrontier.lean` applies only after `UniformDeletion.lean` proves that the prescribed distinguishing citations are realized by actual opposite-side rulings. Shared deletions require distinct aligned IDs and eligibility in every live reading. Generic families may index repeated readings, while the extremal constructions explicitly certify distinct reading IDs.

## Provenance and scope

The legal vocabulary adapts John F. Horty's *Rules and Reasons in the Theory of Precedent* (2011) and *The Logic of Precedent* (2025). None of the six results or proofs were previously published in a journal or conference proceedings, or circulated as a public preprint.

All six results were first developed by the author in the private PrecedentLean v2.0 research suite and also appear in full-library form in the public companion repository [SeldenLean](https://github.com/vinicius-pi/SeldenLean/tree/84e07e519c64ce8b9703728dfd8d45ceca834c51):

- `uniform_deletion_discontinuity`, `shared_restoration_upper_bound`, `shared_restoration_sharp_frontier`, and `shared_pro_facts_collapse` are standalone reconstructions of the corresponding theorems in `PrecedentLean v2.0` and `SeldenLean` (`UniformDeletion`, `SharedRestoration`, `RestorationSharp`, and `StructuralDichotomies`).
- `undeletable_key_obstructs_greedy` adapts the greedy-obstruction counterexample from `PrecedentLean v2.0` / `SeldenLean`, modifying key 0's defendant-side fact in the favorable reading so that the union of the two histories is consistent as well.
- `probe_information_commitment_inversion` packages the probe-inversion theorems from `PrecedentLean v2.0` / `SeldenLean` (`StructuralDichotomies.Probe`) into a single standalone statement.

This repository contains its own self-contained proof development and requires Lean core alone. Horizon counts include the first probe. The model uses flat binary factors, with no inference from formal legality to the authority of an actual court.

## Reproduce

On Linux with the pinned Lean toolchain and working bubblewrap, run:

```sh
lake build && lake test && lake comparator --config comparator.json --paranoid
```

The tests instantiate the conditional theorems, check use of their top-level proof premises, and inspect the transitive axiom inventory. The challenge's six intentional proof holes are confined to the independent statements. The project is licensed under Apache-2.0. See `formalization.yaml` for authorship, sources, automation and review status.
