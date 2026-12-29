# Replay

Native Lean 4.38.0-rc2, Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.
This group has 293 modules. The original 61 consisted of the 19-module
codimension-one canonical-basis proof, a separate six-module
codimension-two Suttles subquotient obstruction, and an eighteen-module
arbitrary-ambient closed-field canonical-basis theorem when dim S <= 3,
five further modules extending this theorem from arbitrary ground fields,
four modules proving a plenary degree bound from a family flag,
and nine modules proving the degree-three bound for the specified
monogenic codimension-one class and its rational sharpness witness.

```sh
lake update
lake exe cache get
bash replay.sh
```

The driver checks the source hashes and the exact Mathlib pin, then
compiles the accepted modules in dependency order. [Public LeanChecker replay](https://github.com/zycxfyh/math-public/actions/runs/52513422060/job/162464676923) checked 82 catalogue declarations. Exploratory uncompiled
candidate sources, private logs and native objects are excluded.

See [verification](VERIFICATION.md).

The 21-module broad codimension-one dimension-independent degree-seven increment gives 82 exact accepted native modules. See the new verification section.

Four actual native ambient and arbitrary-field transfer modules extend the degree-seven theorem, for 86 exact accepted native modules. See the new verification section.

Eleven exact native modules give a rational monogenic rank-five W-dimension-six witness of minimum literal polynomial degree four, for 97 exact accepted native modules. See the new verification section.

Seventeen exact native modules establish the conditional distinct-quadratic-root degree-four bound, for 114 exact accepted native modules. See the new verification section.

106 additional exact accepted native modules establish the sharp uniform original q1 degree-four theorem over arbitrary fields of characteristic different from two and three, for 220 exact accepted native modules. Earlier conditional and weaker bounds are preserved as historical proof increments. See the new verification section.

Six more exact native modules establish the conditional distinct-root unsquared-tail cubic limit, for 226 exact accepted native modules. Earlier universal sharp-four theorem and rational lower witness remain unchanged.

Unified 55-module minimum-dimension increment (281 exact accepted native modules in total) proves cubic degree for dim W<=5 over arbitrary allowed fields, hence the minimum dimension for attaining quartic degree is six. No separate duplicate repeated-only source projection.

Twelve-module idempotent-subclass increment (293 exact accepted native modules in total) proves sharp cubic degree for every allowed field and arbitrary W dimension when a weight-one idempotent exists. The earlier broad-class quartic lower remains unchanged.

## Separate 4.35 zero quotient multiplier recurrence theorem

[Standalone native projection](q0-native-435/README.md) uses independent exact Lean4.35.0/Mathlib56a0058 literal original-equivalent definitions, three proof modules plus independent audit; no cross-version import or old object reuse. Sharp plenary recurrence index 5 under zero quotient multiplier and actual weight-one idempotent, with rational six-coordinate witness. Not a coordinate degree result or 4.38 namespace bridge.

## Standalone literal recurrence upper ten (4.35)

For literal original-equivalent Q0Native.Conditions (monogenic commutative baric algebra of principal rank at most five, stable square-zero codimension-one W containing weight-kernel products), characteristic different from two and three and existence of an actual weight-one idempotent, the original PlenaryAt index 10 upper bound now holds, starting at x at index zero. In the nonzero quotient case an explicit monic polynomial of degree ten annihilates every weight-one plenary sequence. The two formerly conditional operator/seed word guards are derived from the original hypotheses, including normalized p-chart, distinct/repeated quadratic tail or no-crossing cases, and transport to the original generator and quotient lift. In the zero quotient case the prior same-pin upper five and rational sharp index-five witness remain. This is a recurrence-index result, not a coordinate-degree result, and does not establish sharpness at ten or an unrestricted result.

[Same independent q0 / P10 native proof project](q0-native-435/README.md), [original unconditional scoped terminal](q0-native-435/P10NativeGuardOriginal.lean). No cross-version imports.
