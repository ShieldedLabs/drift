# The reduction framework

Start with [Sound.compose](../../Proofs/Framework/Theorems.lean#L125) and
[Sound.knowledge](../../Proofs/Framework/Theorems.lean#L176). Their statements
use **78 definition lines**. Here is how the two results fit together.

1. [Oracle](Oracle.lean) gives a terminating adversary and the verifier access
   to one log. Each new key receives a uniform answer from its own finite,
   nonempty answer type. A repeated key reads the same answer. An abandoned
   attempt stays in the log.
2. [Reduction](Reduction.lean) sends the public claim forward. Extraction
   starts with a witness at the far end and works backwards using the final
   log. For a composition it replays the first verifier to recover the
   intermediate claim, then runs the second extractor before the first.
3. [Soundness](Soundness.lean) bounds the expected output potential minus
   the input potential for **every** rule choosing the downstream witness,
   including rules that inspect the final log. Both terms see that log.
   At the shared boundary the two reductions use the same potential and
   extracted witness. The middle terms cancel, and the bounds add.
4. [Knowledge](Knowledge.lean) measures acceptance without extracting a
   valid witness. At the endpoints, choosing a terminal witness on acceptance
   and none on rejection turns the potential difference into precisely
   that failure indicator. [knowledgeBound](../../Proofs/Framework/Theorems.lean#L140)
   proves this step. To use a different public relation or extractor,
   `Sound.knowledge` requires a proof that successful internal extraction
   implies successful public extraction. The guarantee bounds failure by
   the expected log cost. It makes no efficiency claim.

## The rest of the interface

| Module | Two statements | Full interface | Additional definitions |
| --- | ---: | ---: | --- |
| [Oracle](Oracle.lean) | 28 | 35 | Clean logs and round messages |
| [Reduction](Reduction.lean) | 32 | 53 | Identity, iteration, repacking and initialization |
| [Soundness](Soundness.lean) | 12 | 12 | |
| [Knowledge](Knowledge.lean) | 6 | 6 | |
| [Invocation](Invocation.lean) | 0 | 46 | A caller can retain state across a call. [Scope.sound](../../Proofs/Framework/Invocation.lean#L20) adds the caller's joint entry and return bound to the inner bound. |
| [Accounting](Accounting.lean) | 0 | 9 | Weighted counts, sums over fresh answers and a conditional drift criterion |
| [Transcript](Transcript.lean) | 0 | 9 | A single branch keyed by the statement, prefix and next message |
| **Total** | **78** | **170** | |

Run `lake --wfail build DriftLab experiments.FrameworkReview`. The
[audit](../../../experiments/FrameworkReview.lean) prints the four theorem
signatures linked above, checks their axioms, and rejects imports of protocol
modules from the framework, including its proofs and re-exports.

The first count follows the elaborated types of the two starting theorems
through definitions, constructors and generated helpers. The second starts
from every source definition in the framework. Both count distinct source
lines, excluding comments, blank lines, imports, section scaffolding, theorem
statements and proof bodies. Read the statements alongside the definitions.
This scope is the `DriftLab` reduction API. The older [interaction
framework](../../../README.md#original-interaction-framework) has a separate proof.
