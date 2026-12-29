# Native kernel verification: rank-five square-zero codimension-one subcase

Let K be a field of characteristic different from two and three, V a finite-dimensional K-vector space with a genuine commutative K-bilinear multiplication m and multiplicative linear weight omega. Assume that the algebra is generated under arbitrary nonassociative products by a weight-one element E, and satisfies a principal train identity of rank at most five. Write N=ker omega. In addition assume an E-stable subspace W of N with W*W=0 and N*N contained in W, and dim(N/W)=1. The native theorem uses an explicit complement vector to express this last condition. Over the algebraic closure L of K, it constructs an L-bilinear algebra model of the same dimension, an injective spanning K-to-L semilinear map preserving multiplication, weight and E, and an actual Gonshor canonical basis with the image of E as its first weight-one vector. The reversed weight-zero indexing in the native flag gives exactly the triangular conditions of Definition 2.2. No infinite-field premise is required in the stated restricted theorem. This proves the codimension-one square-zero-ideal subcase of Question 5.13, not the arbitrary q>=2 or unrestricted rank-five claim.

Actual pinned Lean 4.38.0-rc2/f0762daa887268d43a6198ba4c4eed7f8e3ad59b and Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc; 19 accepted
native modules, 127 accepted standard-or-subset axiom
reports including 20 independent terminal
audit reports. Successful worker 64.93 s; total
worker 118.605 s, peak 987 MiB, 16
actual failed diagnostic attempts retained only privately. Positive
rank-five and generation controls, negative rank-six and nongeneration
controls, and separate noncube rank-five and nonassociative generation
controls were accepted by the native kernel. No external model, solver,
native_decide or fresh public-checkout replay claimed.

Exact artifact SHA-256:

- Source-only archive 04795bd7aa771058105a13f209580d4326ba8af0ca5a8716f499b99d19ae42bb; full actual qualification 2a473b58c8e2f6d398da5e7730536e8d4b21cc7f0a44368e89b0cc45247aef93; original native receipt cee54a78156db47150b5601b771abe28f5130dfcb4db5fbfe987d1f630942f62.
- Original source manifest 9bece39bf57aa21fde3b670e45662ca43055d1b9b322e3a2d68ac549928dd5b8; historical compiled-object manifest 5dbf45b011728b7f77b12591ade5da859b8daff0353ea1c2a6909b7efc856160; actual original build order 877488ada6b619b2187a6c609f556a7e194d97f1b4e7e77e67ed056a98754e21.
- Terminal source f2f4aeb004b2a74e6db4e57f09820ffc4ea083e7fc6dc29d6b28a71cccaf5082, object 401d6e6dd89d56c72cacda2a0d6620c1a7f91c549c397b5c5184ef9e93e6a69b, log 175acaea5e7a3975d2381610953f91f58d593ea6b5470b79ba088bec94a4d62b.
- Independent audit source 5d310b2f6a77180259c55604f8b79020cdc7b05c805a26a3f19254e68e6c37f8, object 210ba8d8376478e1616967daed07d144faf369489e6411941268077f4db463d0, log 5db4926a175a8181fff4cbf8012cb6112fac437cf451122d9367c8e7ca32a6e4.
- Public precise source manifest 9bece39bf57aa21fde3b670e45662ca43055d1b9b322e3a2d68ac549928dd5b8; raw 19 exact source bytes match both official archives and D accepted sources.

Terminal `RankFiveCanonical.original_gonshor_after_algebraicClosure`.
The original Question 5.13 is open in general. The unrestricted Statement
of Holgate is already refuted by the original authors in higher ranks;
the rank-five gap and previous ranks and dimensions are credited.
The original 19-module source archive projects the actual q=1 proof
closure only. The separate six-module obstruction below is a later
increment; it does not generalize the original canonical-basis theorem.


## Codimension-two Suttles subquotient obstruction (six additional modules)

For a separate codimension-two obstruction, let K be a field of characteristic different from two and three, U = K^2 in the specified coordinates, and W a K-vector space. Use the literal bilinear metabelian product formula on K x (U x W) and the first-coordinate weight. If the weight-one element (1,0,0) generates the algebra and its principal train rank is at most five, then the Suttles pencil [[0,x,0],[y,0,-x],[0,y,0]] cannot occur on a three-dimensional common invariant subquotient of W. The native theorem specifies injective and surjective K-linear maps intertwining the E-action on W and all pencil operators, and requires exact equality of the induced matrices in the displayed coordinates. The cubic relation forces the E-action on U to be scalar, contradicting generation of U from the one weight-defect vector. This rules out a specific obstruction in split coordinates only; it does not give a canonical basis for arbitrary codimension two, transfer an arbitrary ambient split into the displayed coordinates, classify all nilpotent pencils or solve Question 5.13.

The separately accepted six-module increment used the same exact Lean
4.38.0-rc2/f0762daa887268d43a6198ba4c4eed7f8e3ad59b and Mathlib
b7808c32e98265187e4a9da8ff7380cebbf94efc. Actual 29
accepted axiom reports use only propext, Classical.choice and Quot.sound;
eight reports are from the final independent import. Actual accepted
worker time 21.096 s (all attempts
37.373 s), peak 800 MiB,
5 real failed diagnostics retained privately.
The two controls verify the scalar obstruction equation and detect a
specified nonscalar action. Those controls are not claims of an actual
monogenic counterexample. The original 19 source files are unchanged.

- Source-only archive c60f5b2814139f0b50977a132ce37ca16481a421c4a12a3100bc3a9d2793770f; full native qualification ca8d742d9ee3107ecbf37bcaf7627f9c1a5d03fa3a7b579ce01b5e3d6736f591; exact qualification receipt 23c5f93f6e2863bb2bb2579399ecdd17f8b2321a6eb94ce73a4be4fcfb8e9be8.
- Six-module source-archive manifest 1f887ee3e44b199734ceefa9b6c10e128b02b922ab9c1c3dc14033c8fb6ed413; full-archive manifest 08fbfee28c60673ba6266868f3d3196a3667ff4fdc04556d9fd81ce345e44191; accepted build order 7bbf879c625d99902193b4dd22ffe9371c88bdcf4c636f7cf6d7f1fd88c1b499.
- Terminal source ba6cf68ec110d9bdda039e9c2ecc2fb6263f90b6e7ebc44feb422021dee626dd; native object 8324de0f1fdeb21d007bda360191107991b8b19d0a64306c18ad89405fe43d14; accepted log a645bed57753a791626a1058695208e1cd70c71b3c34ee65722196eac283b21e.
- Independent audit source 3ee1f8fb325818eb396909d8d106b45be08ea1d3474d545ea75ff71654454d42; native object 85bef44360d8b1b107eebbb21abaa28bbe68fce72ccdbea87f1d303e5d206592; accepted log 0784546ec621c17a45babf894f41340a27f48c1fd3f947baf2bd7c2448ec0bfc.
- Combined precise 25-source public manifest 80a98231fec0bcf2875ede7682c401abdf5f93b355b8dc177737a61649ea5a17.

Terminal `RankFiveSuttlesOriginal.no_suttles_subquotient`.
No fresh public-checkout replay or independent external kernel claimed.
