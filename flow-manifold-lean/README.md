# When Does Flow Matching Improve Manifold Adherence?

This Lean 4 project formalizes the core of the theory chapter. Start with the statements of `Scalar.ode_crossing` in `FlowProof/Scalar.lean` and `Evaluation.equal_error` in `FlowProof/Comparison.lean`. All project declarations are under the namespace `FlowProof`.

## Reproduce the checks

Use Lean through elan, Git, Bash and Python 3. Run these commands in the extracted project directory with network access for the first dependency download.

```bash
lake update
lake exe cache get
bash verify.sh
```

The project pins Lean and mathlib to v4.19.0. The script compiles every project module into a fresh temporary directory with warnings treated as errors, imports the aggregate module and runs the axiom audit. It fails if the audit is incomplete or uses dependencies outside the allowed set. It does not read the archived log to decide success. For a persistent build and interactive inspection, use the following commands.

```bash
lake build
lake env lean Audit.lean
```

The recorded run used a local mathlib cache and a clean output directory. No compiled project files are distributed. The report describes the mathematical scope and the files included in the package.

## How to inspect a result

After a persistent build, create a file named Inspect.lean in this directory with the following content and run `lake env lean Inspect.lean`.

```lean
import FlowProof
#print FlowProof.Design
#print FlowProof.Rollout
#print FlowProof.Evaluation
#check FlowProof.Scalar.ode_crossing
#check FlowProof.Evaluation.equal_error
#print axioms FlowProof.Gain.g_strict
#print axioms FlowProof.Scalar.ode_crossing
```

The first three commands expose all assumptions bundled into the general comparison. The scalar theorem has its assumptions in the statement itself. The verification report maps theorem names to the chapter and identifies open steps.
