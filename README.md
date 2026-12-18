# Drift

Drift is a Lean library for proving knowledge soundness against adaptive oracle
queries. A reduction sends a public claim forward and extracts a witness
backwards. Two reductions can share a boundary and add their expected costs.

```lean
import Drift
#check Drift.Sound.compose
#check Drift.Sound.knowledge
```

[Drift.lean](Drift.lean) imports just the framework. Each other domain has its
own imports. For example, `import Drift.Data.Bytes` gives the byte operations
using only Lean. `import Drift.Data.Proofs.Bytes` adds the corresponding proofs.

## Review the framework

Start with [composition](Drift/Core/Proofs/Theorems.lean#L125) and
[knowledge extraction](Drift/Core/Proofs/Theorems.lean#L176). The table counts
the definitions behind these two statements and the complete framework.

| Read in order | Two statements | Full framework | What to check |
| --- | ---: | ---: | --- |
| [Oracle](Drift/Core/Oracle.lean) | 28 | 35 | Each new key gets a uniform answer of its own finite type. Repeated queries reuse the answer. Abandoned attempts stay in the log. |
| [Reduction](Drift/Core/Reduction.lean) | 32 | 46 | The verifier replays the first step to recover the intermediate claim. The extractors run in reverse order. |
| [Soundness](Drift/Core/Soundness.lean) | 12 | 12 | Both potentials use the final log. The bound holds for every choice of downstream witness, even one made after seeing that log. |
| [Knowledge](Drift/Core/Knowledge.lean) | 6 | 6 | The failure event is acceptance without extracting a valid public witness. |
| [Accounting](Drift/Core/Accounting.lean) | 0 | 9 | Charge only first answers and bound conditional changes in potential. |
| [Invocation](Drift/Core/Invocation.lean) | 0 | 46 | A caller can perform work on either side of a reduction using the same oracle. |
| [Preservation](Drift/Core/Preservation.lean) | 0 | 4 | Honest execution and public replay preserve an invariant. |
| **Definition lines** | **78** | **158** | |

At a shared boundary the two potentials use the same witness and cancel.
At the endpoints, choose a terminal witness on acceptance and none on
rejection. The potential difference becomes the failure indicator.
[knowledgeBound](Drift/Core/Proofs/Theorems.lean#L140) proves this step.
`Sound.knowledge` also requires a proof that internal success implies public
success when the extractor or relation changes. The conclusion bounds failure
by the expected cost of the log. It makes no efficiency claim.

## Review one construction

The files directly in a domain give the definitions to inspect. A domain can
have several independent interfaces. Follow the imports of the chosen claim.
Each `Proofs/` directory contains its derivations and proof-specific helpers.

| Domain | Start here | What the proofs cover |
| --- | --- | --- |
| Data | [Bits](Drift/Data/Bits.lean), [bytes](Drift/Data/Bytes.lean), [tree paths](Drift/Data/BitPath.lean) | [Packing and inverses](Drift/Data/Proofs/). Packed bits and byte slices start at the low end. The first tree branch is the high bit. |
| Probability | [Finite draws](Drift/Probability/Draw.lean), [uniform maps](Drift/Probability/Uniform.lean) | [Averages, probabilities and a rank bound](Drift/Probability/Proofs/) |
| Oracle | [Disjoint families](Drift/Oracle/Join.lean), [renaming](Drift/Oracle/Rename.lean), [tables](Drift/Oracle/Table.lean), [allowances](Drift/Oracle/Allowance.lean) | [Changes of coordinates and adaptive query costs](Drift/Oracle/Proofs/) |
| Binary | [Multilinear tables](Drift/Binary/Tables.lean), [indices](Drift/Binary/Index.lean), [agreement](Drift/Binary/Agreement.lean) | [Evaluation, batching and address identities](Drift/Binary/Proofs/) |
| Sumcheck | [Round](Drift/Sumcheck/Round.lean), [protocol](Drift/Sumcheck/Protocol.lean) | [Soundness and extraction](Drift/Sumcheck/Proofs/) for equality-weighted quadratic sums |
| Lane skip | [Interpolation](Drift/LaneSkip/Interpolation.lean), [protocol](Drift/LaneSkip/Protocol.lean) | [Reducing 64 zero claims to one sumcheck](Drift/LaneSkip/Proofs/Protocol.lean) |
| Frobenius | [Switch](Drift/Frobenius/Switch.lean), [protocol](Drift/Frobenius/Protocol.lean) | [Packing and soundness](Drift/Frobenius/Proofs/) for a 128-bit basis |
| Folding | [Claims](Drift/Folding/Claims.lean), [stage](Drift/Folding/Stage.lean), [projection](Drift/Folding/Projection.lean), [disclosure](Drift/Folding/Disclosure.lean) | [Honest execution, local bounds and recovery](Drift/Folding/Proofs/) |
| Coding | [List bound](Drift/Coding/ListBounds.lean), [probes](Drift/Coding/Probes.lean), [triples](Drift/Coding/Triples.lean) | [Packing, Johnson bounds, collisions and interleaving](Drift/Coding/Proofs/) |
| Decoding | [Reader and correction radius](Drift/Decoding/Reader.lean), [product tree](Drift/Decoding/Tree.lean), [matrix updates](Drift/Decoding/Matrix.lean) | [Interpolation, decoding with erasures and cost](Drift/Decoding/Proofs/) |
| Merkle | [Sparse binary multiproofs](Drift/Merkle/Frontier.lean) | [Exact consumption and sibling count](Drift/Merkle/Proofs/Frontier.lean) |
| Fiat–Shamir | [Compression domain](Drift/FiatShamir/Compression.lean), [chain](Drift/FiatShamir/Chain.lean) | [State cardinality and collision accounting](Drift/FiatShamir/Proofs/) for an ideal oracle with BLAKE3-shaped inputs and outputs |

Sumcheck takes three tables and a claimed sum. The optional lane skip feeds
it one interpolated claim. Frobenius works independently on a [binary
functional](Drift/Binary/Functional.lean). Applications supply any R1CS
interpretation of the tables and decide how to compose these reductions.

The [64-lane skip](Drift/LaneSkip/Protocol.lean) is one particular
construction. Its interpolants have degree at most 63. A quadratic expression
therefore has degree at most 126, and the proposal specifies 64 zeros and 63
other values at distinct nodes. The [proof](Drift/LaneSkip/Proofs/Protocol.lean)
and rate use those numbers. The caller chooses the field, embeds the nodes and
decides whether to use this variant. The knowledge results for intermediate
reductions require a sound continuation.

## Review an application

Start at the application's final theorem. Follow its type through definitions
and constructors, including implicit arguments. This may reach only a few
equations from a domain. The proof may use much more of Drift. Keep the
application specification, parameters, protocol order, concrete verifier
and implementation correspondence in the application.

## Build and check

```sh
lake --wfail build +Drift Audit.Framework
lake --wfail build
```

The first command checks the framework in isolation. [Audit.Framework](Audit/Framework.lean)
checks its import boundary and theorem axioms, prints the signatures and counts
each nonblank, noncomment source line in the reached declaration ranges once.
It follows theorem types and definition bodies, excluding proof scripts.
The second command builds all domains. [Audit.Library](Audit/Library.lean)
checks that the interfaces import no proof modules. [Audit.Reductions](Audit/Reductions.lean)
checks the import directions above, including proof dependencies. It also checks that each named proof establishes the advertised proposition and
uses only the standard Lean axioms.

This is a breaking change. The reduction namespace is `Drift`. Replace
`DriftLab`, `library.*` and `examples.*` imports with the modules above.
The former interaction engine and experimental protocols have been retired.
