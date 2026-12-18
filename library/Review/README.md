# What to read

| Question | Start here |
| --- | --- |
| Why do costs add, and what does extraction guarantee? | [Framework](Framework/README.md) follows two theorem statements back to 78 definition lines. The full reduction interface occupies 170. |
| What does a particular construction check? | [Library](Library/README.md) links each set of equations to its own claims, assumptions and proofs. |
| What does an application guarantee? | Start at its final theorem. Follow definitions in its elaborated type, including implicit arguments. A consumer can use just part of one module. |

The framework works for a family of finite, nonempty answer types. It can
be built and reviewed without any construction in the library. Protocol
proofs use the framework to put bounds on concrete reductions.

## Example application

Recovery's high-level statement uses 99 Drift definition lines. Identifying
the verifier adds 74. Of those **173** lines, 27 come from
[Oracle](Framework/Oracle.lean) and 146 from the six [library interfaces](Library/).
For example, replay on an already completed log matters for composing
extractors, but the high-level verifier only runs the oracle experiment.

The application supplies its specification, concrete parameters, query
domains, arrangement of reductions, masking, verifier and security bounds.
Its reader can present those together with exactly the definitions it uses.
A reader should check that every reached Drift definition is in the allowed
review modules. Adding an unrelated module should leave that check unchanged.
