# Local tournament arc reversal and directed simple cycles

[Original question 1](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/b6fe7d859c0423d83266ac31f855021101e0bb55/FormalConjectures/Other/AdamConjecture.lean). Native predicates specialized from the Formal Conjectures Authors; Thomassen 2023, DOI 10.1016/j.jctb.2023.01.005; original tournament variant BR79/BG09. Scope remains conditional. [License](LICENSE-FC-Apache-2.0.txt) · [Attribution](THIRD-PARTY-NOTICE.md).

Under the stated out-/in-neighbourhood inclusion conditions, reversing the given arc in a finite tournament does not increase the total number of directed simple cycles over all lengths, and strictly decreases that total when the specified directed triangle exists. Local transfer only, no existence of such an arc or full Adam tournament conjecture. Prior directed-graph counterexamples credited; no priority.

[Lead native theorem](FCAdamLocalCount.lean) · [Qualification](NATIVE-PUBLIC-VERIFICATION.json). 4 exact accepted modules and 10 distinct catalogue declarations; standard axioms or subsets, zero sorry. Actual false controls are text only, outside successful builds.

- Scope fc-adam-local-tournament-arc-reversal: 10 audit names; terminals FCAdamLocal.local_cycle_nonincrease, FCAdamLocal.local_cycle_strict, FCAdamLocal.local_tournament
