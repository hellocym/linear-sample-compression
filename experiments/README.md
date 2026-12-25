# Finite experiments and exact certificates / 有限实验

Run commands from the repository root. The proof results are under proofs/; these experiments test restricted finite instances, not the general conjecture.

## Verify the saved evidence (standard library only)

    python experiments/verify_all.py

This checks every JSON certificate under [audit/SC06/certificates](../audit/SC06/certificates/) and independently enumerates the 720 fixed global orders for the six-row priority example. A positive result here verifies only the stated finite instance. A certificate produced by a solver is checked using exact integer or rational arithmetic without trusting the solver.

## Re-run searches

Install the recorded search dependencies first: python -m pip install -r experiments/requirements.txt.

| Script | Purpose |
|---|---|
| [trace_feasibility.py](trace_feasibility.py) | Shared selectable trace pools; exact Fraction check for feasible solutions; numerical MILP infeasibility is not proof |
| [trace_discrete_oracle.py](trace_discrete_oracle.py) | Small seed budgets 0–2; exact Boolean feasibility and independently checkable UNSAT tree |
| [trace_list_oracle.py](trace_list_oracle.py) | Fixed lists per trace cell, exact fit on all realizable partial samples |
| [trace_priority_separation.py](trace_priority_separation.py) | Flexible selector versus all fixed global orders on the six-row VC2 class |
| [proper_priority_oracle.py](proper_priority_oracle.py) | Exact weak law and per-key weighted counterexample for fixed proper priority learners |
| [prior_density_oracle.py](prior_density_oracle.py) | Exact shared key priors with pointwise density domination; implies KL radius, but UNSAT does not rule out KL laws |
| [xor_factor_oracle.py](xor_factor_oracle.py) | Exact finite XOR containment search and independent positive verifier |
| [same_xor_obstruction.py](same_xor_obstruction.py) | Exhaustive no-five-clique certificate for the five-coordinate affine self-XOR obstruction |

Examples:

    python experiments/trace_feasibility.py --case stars --n 3 --budget 1 --output certificate.json
    python experiments/trace_feasibility.py --verify certificate.json
    python experiments/trace_discrete_oracle.py --verify audit/SC06/certificates/discrete-n4-budget1-unsat.json
    python experiments/trace_list_oracle.py --budget 1 --cap 2 --output list-certificate.json
    python experiments/trace_priority_separation.py
    python experiments/proper_priority_oracle.py --case sparse --d 2 --output sparse-certificate.json
    python experiments/prior_density_oracle.py --case hard --mode free --frontier --output prior-certificate.json
    python experiments/proper_priority_oracle.py --case plane --q 3 --scan 20 --output plane-certificate.json

Saved [search logs](../audit/SC06/logs/) distinguish exact verified cases from exploratory search results.

See [structural decomposition notes](../docs/SC06StructuralDecompositionNotes.md) for the exact finite XOR obstruction and search results.
