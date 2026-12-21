# Soundness of Sunstone

Sunstone is a tool for solving instances of the Boolean satisfiability problem. It uses [Verus](https://github.com/verus-lang/verus) to verify the correctness of certain conditions of its output. This document is an investigation of what those conditions are, what assumptions are made, what caveats apply, and in which ways things can still go wrong.

**This is a living document and may occasionally be updated.** It assumes familiarity with the basics of Boolean satisfiability, and the incremental SAT solving interfaces [IPASIR](https://fmv.jku.at/papers/BalyoBiereIserSinz-AI-16.pdf) and [IPASIR-UP](https://doi.org/10.4230/LIPIcs.SAT.2023.8).

**Important:** if you believe you have found a soundness or security bug in Sunstone, please follow the guidance in [Reporting Security Issues](https://github.com/yaspar-org/sunstone?tab=security-ov-file#reporting-security-issues).

## What is proven

We use Verus to prove *partial correctness* conditions for Sunstone. In other words, if Sunstone says that a formula is satisfiable or unsatisfiable, that answer is correct. We do not claim or prove *total correctness*, which means that Sunstone may fail to produce any answer at all, either by not terminating or by saying the result is "unknown."

Verus is part of our continuous integration (CI), meaning we run `cargo verus verify` for each commit to this repository, and we include instructions for running Verus yourself in the README to confirm its output. At the same time, we recommend using official releases of Sunstone rather than choosing to rely on specific commits.

### Solving a single formula

In Verus, we define the following specification for solving a single input formula *F*, given as a set of clauses in CNF.

- **If Sunstone responds that *F* is unsatisfiable,** there does not exist an assignment to the variables of *F* under which *F* would evaluate to true.

- **If Sunstone responds that *F* is satisfiable**, it has found an assignment under which *F* evaluates to *true*. More precisely, it has found a partial assignment *a* such that, if *a'* is any total assignment to the variables of *F* that agrees with *a* on all variables in the domain of *a*, then the assignment *a'* satisfies *F.*
- **If Sunstone responds with "unknown,"** we claim nothing about the satisfiability of *F*.

Notice the direction of these implications: we do not specify Sunstone will provide a response for *F.* A solver which never answers, or answers "unknown" on every input, vacuously meets this specification.

### Incremental solving under assumptions

Sunstone exposes an interface for IPASIR-like incremental solving, with methods for adding new clauses, adding literals as assumptions, and solving the current set of clauses under the given set of assumptions. In this setting we primarily specify soundness on the value returned by each "solve" call:

- **If a solve call returns unsatisfiable**, then there does not exist an assignment satisfying the currently assumed literals which would also satisfy the set of clauses.

- **If a solve call returns satisfiable**, Sunstone has found an assignment *a* under which the conjunction of all added clauses evaluates to *true* (as before, *a* may be a partial assignment), such that *a* assigns and satisfies all of the currently assumed literals.
- **If Sunstone responds with "unknown,"** as before we claim nothing about the satisfiability of the current clause set given the current assumptions.

Our complete specification of this interface and its methods is provided in [ipasir.rs](ipasir-spec/src/ipasir.rs) in the ipasir-spec crate.

### Incremental solving with user propagators

Sunstone supports the use of user propagators as in the IPASIR-UP paradigm. In this setting, the IPASIR interface is extended to also allow for the addition of new clauses (as well as the ability to provide other information and steering guidance) via user-defined callbacks that are invoked throughout Sunstone's internal search.

Here, our primary soundness specifications extend those in the previous section.

- **If a solve call returns unsatisfiable**, then there does not exist an assignment satisfying all of: (a) the currently assumed literals, (b) clauses added via Sunstone's interface, and (c) clauses added by a connected user propagator.

- **If a solve call returns satisfiable**, Sunstone has found an assignment *a* meeting two conditions:

  - Under *a*, the conjunction of all clauses evaluates to *true* (both the clauses added via Sunstone's interface and the non-forgettable clauses added by a connected user propagator). As before *a* must assign and satisfy all of the currently assumed literals, but otherwise may be a partial assignment.
  - If there is a connected user propagator, then it accepted *a* as a result via its `cb_check_found_model` callback.
- **If Sunstone responds with "unknown,"** as before we claim nothing about the satisfiability of the current clause set given the current assumptions.

Our complete specification for the user propagator and the associated solver interface are provided in [external_propagator.rs](ipasir-spec/src/external_propagator.rs) and [ipasir_up.rs](ipasir-spec/src/ipasir_up.rs).

## Potential gaps

Verification, using Verus or any other tool, is a strong way of improving confidence in the correctness of code, but it is not a perfect guarantee that programs always behave exactly as you may want them to. In this section we state specific gaps we have identified that exist with respect to the soundness of Sunstone.

The figure shows how the gaps fit together, and the sections below cover each one and how we mitigate it.

![Diagram of how the soundness gaps fit together](soundness_diagram.jpeg)

We strongly encourage all users of Sunstone to review these gaps and consider their impacts on your applications. If you have any questions or concerns about these, or if anything is unclear, please feel free to reach out to us, for example by [creating an issue](https://github.com/yaspar-org/sunstone/issues/new). However, as stated at the beginning of this doc, if you believe you have found a soundness or security bug in Sunstone, please refer to [Reporting Security Issues](https://github.com/yaspar-org/sunstone?tab=security-ov-file#reporting-security-issues).

### Gap A. Issues in our specification

We use Verus to check that our implementation of Sunstone meets the specifications we write. In the previous section of this doc, we describe our main specifications informally in English, but verification is done with respect to how they are written formally in code.

If there are differences between what is expressed in our formal specifications and how we, or others, believe the solver should behave, then Sunstone may not provide answers that match expectations. Our best mitigation for this is review, whether by users, specification review tools, or by the automated reasoning community. Our specifications are open-source in this repository, and most top-level specifications are in the separate [ipasir-spec crate](ipasir-spec), which is kept small and easy to read. Other mitigations include traditional testing and regular fuzzing.

### Gap B. Problems in trusted (unverified) code

There is unverified, or "trusted," code that Sunstone includes or relies on such as:

- **Some components of I/O.** Sunstone parses input formulas provided as DIMACS format CNF files, but we do not yet prove properties of our parser. Our proofs apply to the formula after parsing, so a parser bug could lead Sunstone to correctly solve a different formula than the one in your file. We also do not prove correct CLI input parsing or anything about printing to stdout or writing to file. We are looking into how we can increase confidence with respect to I/O.
- **Trusted contracts.** Verus has no specifications for a few `std` functions that Sunstone calls, so we write contracts for them in [src/specs/standard_library.rs](src/specs/standard_library.rs). Verus assumes these without proof.
- **User code.** Programs that call Sunstone may not be verified, so nothing checks that they meet the preconditions of Sunstone's interface. With a user propagator connected, our results also assume the propagator meets the `ExternalPropagator` contract. Sunstone checks some of these conditions at runtime and panics if they fail, but not all of them.
- **Compilation:** users build with plain `cargo build`, so ghost-code erasure, `rustc` and LLVM are trusted.

For a single formula, you can check Sunstone's answer independently: evaluate the printed model against your input file, or check the LRAT proof with a separate proof checker.

### Gap C. Bugs in Verus or its dependencies

As with any formal verification tools or frameworks, Verus may itself contain bugs, and so can its dependencies. If Verus accepts an invalid proof, code that does not meet its specification will still pass verification.

- For Verus itself, known soundness issues are tracked in the [Verus issue tracker](https://github.com/verus-lang/verus/issues?q=label%3Asoundness).
- Z3, the SMT solver Verus primarily relies on, also can have [issues](https://github.com/Z3Prover/z3/issues).

