import GeorgesTerminal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The skeleton: a cubic bipartite graph with 154 vertices

The two classes `A` and `C` are both `Fin 77`. The graph is given by the function `nb`, where
`nb c k` is the `k`-th neighbour in `A` of the vertex `c` of `C`. So the edges are the pairs
`(c, k)`. The graph is the cube with the four vertices on its C side replaced by the Georges–Kelmans graph minus
its vertex `0`.

* `nb_injective` and `incA_spec`: the graph is simple and cubic.
* `three_crossing`: it is 3-edge-connected.
* `three_exceptions`: a connected set of edges that meets every vertex of `C` has at least four
  vertices whose degree is not two.
-/

namespace ConnectedEdgePartitions

open Finset Georges

namespace Table

/-- The end in `A` of the edge with number `g = 3 * c + k`. -/
def nbN (g : ℕ) : ℕ := 236289814865068552655662805557711959299803519152896030040512797106914847422786773040749943725940031637455217925569751120754795912390902127804212532596117527922680267746762602743924248433957588040973785117206024807255356600994531014805560140235409490443902449397013799397573447024497632028019924765826341157053569626010604093252672977911954764643659089309284553233514528221627900950293406380819732570080364972115891500238261682431547725609866655801362798356480666995817027358440111673152438227816128634454614310532514961339644188688235384347386238642619663 / 256 ^ g % 256

/-- The three edges at the vertices of `A`. -/
def inN (n : ℕ) : ℕ := 30150131387076410357139175734141943061003683120675217238423241862966495702084842133272384725290256275441911979008551727417372205681830796237345689209439523916476070256250279988511071351592922439991273844171087619345070315737316782218086962775694991501332101063819854331556470727710674608106160162596624216231072375033837780208909452199864281371658753244647010029912794563128752427149206084352363318053590844995319801288264649761170832397269720139071613552415580491219280159456673164809334304254053565843132207047137101434629207983749822574201725472861004737269446791134186931996670571115651389330803592770211357326996631008335 / 512 ^ n % 512

/-- The label `50 * i + j` of a vertex of `A` that is the vertex `j` of the copy `i`.
The label is `0` for a vertex outside the four copies. -/
def labA (a : ℕ) : ℕ := 9971969147259842854800517586582632926739010031696415564389616453569431971698883125753065578476917936107820579852673410434752175949223851170847848931720726261404286021653011947122985938380852028360284841181184 / 512 ^ a % 512

/-- The same labels for `C`. -/
def labC (c : ℕ) : ℕ := 45709528074028973659179973589184237034522837576787911266441509423487102378440234901470106544951644949112267027830761989652968007616754580427243366370509306078862050228070987883620924206465475334565016601 / 512 ^ c % 512

/-- The number of the edge `e` of the copy `i` is `em (75 * i + e)`. -/
def em (n : ℕ) : ℕ := 1688746817494636939605852414271711870485561951764243117855845045785071204172507359490773413215894870036723464244509729299750966738363953055057695603502251758870015708350084651034717310213129856403377765952336034068249930485470053946003218271870100662948967683579941336777491904480462764008546104754649855974484533589236175560704097490555322941695454652543113421462552805048544324366869201493185839836874083319629302852576779325041225925324309540698009335060124375139808772774625444611538578402597349165813624804944566879835036960383769011598967347152638021903019257558877510372988730888296392731867320647418368 / 512 ^ n % 512

/-- The vertex with label `n`. The vertices of `C` are shifted by 77. -/
def vm (n : ℕ) : ℕ := 7261804705353430331831181294400677750551983891037963739460296832630880391016288818760979594190536809161300939632072532519739161941285545797436204877668853545726566543062048954542790110998091453081301521571160225976387966068184824059134896506432581214292560926303284990919718032172244942606347563671821484394365130946616240672025708871024125990197998387450033929056637880341542168927550329451563146517416448 / 512 ^ n % 512

/-- The vertex of the copy `i` with the given label, or `0` outside this copy. -/
def rel (i l : ℕ) : ℕ := if l / 50 = i then l % 50 else 0

theorem nbN_lt : ∀ g < 231, nbN g < 77 := by decide +kernel

theorem inN_lt : ∀ n < 231, inN n < 231 := by decide +kernel

theorem nbN_inN : ∀ a < 77, ∀ k < 3, nbN (inN (3 * a + k)) = a := by decide +kernel

theorem inN_nbN : ∀ g < 231, inN (3 * nbN g) = g ∨ inN (3 * nbN g + 1) = g ∨
    inN (3 * nbN g + 2) = g := by decide +kernel

theorem inN_ne : ∀ a < 77, inN (3 * a) ≠ inN (3 * a + 1) ∧ inN (3 * a) ≠ inN (3 * a + 2) ∧
    inN (3 * a + 1) ≠ inN (3 * a + 2) := by decide +kernel

theorem nbN_ne : ∀ c < 77, nbN (3 * c) ≠ nbN (3 * c + 1) ∧ nbN (3 * c) ≠ nbN (3 * c + 2) ∧
    nbN (3 * c + 1) ≠ nbN (3 * c + 2) := by decide +kernel

theorem em_ends : ∀ i < 3, ∀ e < 75, em (75 * i + e) < 231 ∧
    ((rel i (labA (nbN (em (75 * i + e)))) = eu e ∧ rel i (labC (em (75 * i + e) / 3)) = ev e) ∨
     (rel i (labA (nbN (em (75 * i + e)))) = ev e ∧ rel i (labC (em (75 * i + e) / 3)) = eu e)) := by
  decide +kernel

theorem em_inc' : ∀ i < 3, ∀ j < 50, j = 0 ∨
    (vm (50 * i + j) < 77 ∧ rel i (labA (vm (50 * i + j))) = j ∧
      ∀ k < 3, em (75 * i + inc j k) = inN (3 * vm (50 * i + j) + k)) ∨
    (77 ≤ vm (50 * i + j) ∧ vm (50 * i + j) < 154 ∧ rel i (labC (vm (50 * i + j) - 77)) = j ∧
      ∀ k < 3, em (75 * i + inc j k) = 3 * (vm (50 * i + j) - 77) + k) := by
  decide +kernel

theorem em_inc (i : ℕ) (hi : i < 3) (j : ℕ) (hj : j < 50) (h0 : j ≠ 0) :
    (vm (50 * i + j) < 77 ∧ rel i (labA (vm (50 * i + j))) = j ∧
      ∀ k < 3, em (75 * i + inc j k) = inN (3 * vm (50 * i + j) + k)) ∨
    (77 ≤ vm (50 * i + j) ∧ vm (50 * i + j) < 154 ∧ rel i (labC (vm (50 * i + j) - 77)) = j ∧
      ∀ k < 3, em (75 * i + inc j k) = 3 * (vm (50 * i + j) - 77) + k) :=
  (em_inc' i hi j hj).resolve_left h0

theorem vm_labA : ∀ a < 77, ∀ i < 3, rel i (labA a) ≠ 0 →
    vm (50 * i + rel i (labA a)) = a := by decide +kernel

theorem vm_labC : ∀ c < 77, ∀ i < 3, rel i (labC c) ≠ 0 →
    vm (50 * i + rel i (labC c)) = 77 + c := by decide +kernel

theorem inc_lt : ∀ j < 50, ∀ k < 3, inc j k < 75 := by decide +kernel

theorem outside : ∀ i < 3, ∃ c < 77, rel i (labC c) = 0 := by decide +kernel

theorem rel_lt (i l : ℕ) : rel i l < 50 := by
  unfold rel; split_ifs <;> omega

theorem rel_unique {i i' l : ℕ} (h : rel i l ≠ 0) (h' : rel i' l ≠ 0) : i = i' := by
  unfold rel at h h'
  split_ifs at h h' <;> omega

end Table

open Table

/-- The `k`-th neighbour in `A` of the vertex `c` of `C`. -/
def nb (c : Fin 77) (k : Fin 3) : Fin 77 := ⟨nbN (3 * c + k), nbN_lt _ (by omega)⟩

/-- The three edges at a vertex of `A`. -/
def incA (a : Fin 77) (k : Fin 3) : Fin 77 × Fin 3 :=
  (⟨inN (3 * a + k) / 3, by have := inN_lt (3 * a + k) (by omega); omega⟩,
   ⟨inN (3 * a + k) % 3, by omega⟩)

theorem nb_injective (c : Fin 77) : Function.Injective (nb c) := by
  intro k k' h
  have h' : nbN (3 * c + k) = nbN (3 * c + k') := congrArg Fin.val h
  have := nbN_ne c c.2
  fin_cases k <;> fin_cases k' <;> simp_all

theorem incA_injective (a : Fin 77) : Function.Injective (incA a) := by
  intro k k' h
  have h1 : inN (3 * a + k) / 3 = inN (3 * a + k') / 3 := congrArg (fun p => (p.1 : ℕ)) h
  have h2 : inN (3 * a + k) % 3 = inN (3 * a + k') % 3 := congrArg (fun p => (p.2 : ℕ)) h
  have h' : inN (3 * a + k) = inN (3 * a + k') := by omega
  have := inN_ne a a.2
  fin_cases k <;> fin_cases k' <;> simp_all

theorem incA_spec (a c : Fin 77) (k : Fin 3) : nb c k = a ↔ ∃ t, incA a t = (c, k) := by
  constructor
  · rintro rfl
    have key : ∀ t : Fin 3, inN (3 * nbN (3 * c + k) + t) = 3 * c + k →
        ∃ t, incA (nb c k) t = (c, k) := by
      intro t ht
      refine ⟨t, ?_⟩
      ext
      · change inN (3 * nbN (3 * c + k) + t) / 3 = c
        omega
      · change inN (3 * nbN (3 * c + k) + t) % 3 = k
        omega
    rcases inN_nbN (3 * c + k) (by omega) with h | h | h
    · exact key 0 h
    · exact key 1 h
    · exact key 2 h
  · rintro ⟨t, ht⟩
    have h1 : inN (3 * a + t) / 3 = c := congrArg (fun p => (p.1 : ℕ)) ht
    have h2 : inN (3 * a + t) % 3 = k := congrArg (fun p => (p.2 : ℕ)) ht
    have h3 := nbN_inN a a.2 t t.2
    ext
    change nbN (3 * c + k) = a
    rw [← h3]
    congr 1
    omega

/-- The degree of a vertex of `C` in the set `F` of edges. -/
def degC {C : Type*} (F : C → Fin 3 → Prop) [∀ c k, Decidable (F c k)] (c : C) : ℕ :=
  #{k | F c k}

/-- The degree of a vertex of `A` in the set `F` of edges. -/
def degA {A C : Type*} [Fintype C] [DecidableEq A] (nb : C → Fin 3 → A) (F : C → Fin 3 → Prop)
    [∀ c k, Decidable (F c k)] (a : A) : ℕ :=
  #{p : C × Fin 3 | nb p.1 p.2 = a ∧ F p.1 p.2}

theorem degC_eq_sum {C : Type*} (F : C → Fin 3 → Prop) [∀ c k, Decidable (F c k)] (c : C) :
    degC F c = (decide (F c 0)).toNat + (decide (F c 1)).toNat + (decide (F c 2)).toNat := by
  rw [degC, card_filter, Fin.sum_univ_three]
  simp only [Bool.toNat, Bool.cond_decide]

theorem degA_eq_sum (F : Fin 77 → Fin 3 → Prop) [∀ c k, Decidable (F c k)] (a : Fin 77) :
    degA nb F a = (decide (F (incA a 0).1 (incA a 0).2)).toNat +
      (decide (F (incA a 1).1 (incA a 1).2)).toNat +
      (decide (F (incA a 2).1 (incA a 2).2)).toNat := by
  have : (univ.filter fun p : Fin 77 × Fin 3 => nb p.1 p.2 = a ∧ F p.1 p.2) =
      (univ.filter fun t => F (incA a t).1 (incA a t).2).map ⟨incA a, incA_injective a⟩ := by
    ext ⟨c, k⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk, incA_spec]
    constructor
    · rintro ⟨⟨t, ht⟩, h⟩
      exact ⟨t, by rw [ht]; exact h, ht⟩
    · rintro ⟨t, h, ht⟩
      rw [ht] at h
      exact ⟨⟨t, ht⟩, h⟩
  rw [degA, this, card_map, card_filter, Fin.sum_univ_three]
  simp only [Bool.toNat, Bool.cond_decide]

section Exceptions

variable (F : Fin 77 → Fin 3 → Prop) [∀ c k, Decidable (F c k)]

/-- The set `F` in terms of edge numbers. -/
def code (g : ℕ) : Bool :=
  if h : g < 231 then decide (F ⟨g / 3, by omega⟩ ⟨g % 3, by omega⟩) else false

theorem code_pair (c : Fin 77) (k : Fin 3) : code F (3 * c + k) = decide (F c k) := by
  have h : 3 * (c : ℕ) + k < 231 := by omega
  have h1 : (⟨(3 * (c : ℕ) + k) / 3, by omega⟩ : Fin 77) = c := Fin.ext (show (3 * (c : ℕ) + k) / 3 = c by omega)
  have h2 : (⟨(3 * (c : ℕ) + k) % 3, by omega⟩ : Fin 3) = k := Fin.ext (show (3 * (c : ℕ) + k) % 3 = k by omega)
  simp only [code, h, dite_true, h1, h2]

theorem code_inN (a : Fin 77) (k : Fin 3) :
    code F (inN (3 * a + k)) = decide (F (incA a k).1 (incA a k).2) := by
  rw [← code_pair]
  congr 1
  simp only [incA]
  omega

variable {F}

set_option maxRecDepth 2000 in
/-- One of the four copies contains a vertex whose degree in `F` is not two. -/
theorem copy_exception
    (hF : ∀ (TA TC : Fin 77 → Prop), (∀ c k, F c k → (TA (nb c k) ↔ TC c)) →
      ∀ c c', TC c → TC c') (i : ℕ) (hi : i < 3) :
    (∃ a : Fin 77, rel i (labA a) ≠ 0 ∧ degA nb F a ≠ 2) ∨
      ∃ c : Fin 77, rel i (labC c) ≠ 0 ∧ degC F c ≠ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hA, hC⟩ := hcon
  set x : ℕ → Bool := fun e => code F (em (75 * i + e)) with hx
  have hd : DegTwo x := by
    intro j hj h0
    rcases em_inc i hi j hj h0 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · have := hA ⟨_, h1⟩ (by rw [h2]; exact h0)
      rw [degA_eq_sum, ← code_inN, ← code_inN, ← code_inN] at this
      simp only [hx, h3 0 (by omega), h3 1 (by omega), h3 2 (by omega)]
      exact this
    · have := hC ⟨vm (50 * i + j) - 77, by omega⟩ (by rw [h3]; exact h0)
      rw [degC_eq_sum, ← code_pair, ← code_pair, ← code_pair] at this
      simp only [hx, h4 0 (by omega), h4 1 (by omega), h4 2 (by omega)]
      exact this
  have hcut : ∀ S : ℕ → Prop, ¬ S 0 → (∃ j < 50, S j) →
      ∃ e < 75, x e = true ∧ ¬ (S (eu e) ↔ S (ev e)) := by
    rintro S h0 ⟨j, hj, hS⟩
    by_contra hno
    push Not at hno
    have hj0 : j ≠ 0 := by rintro rfl; exact h0 hS
    -- an edge of the copy does not leave `S`
    have hedge : ∀ g, code F g = true → (∃ e < 75, em (75 * i + e) = g) →
        (S (rel i (labA (nbN g))) ↔ S (rel i (labC (g / 3)))) := by
      rintro g hg ⟨e, he, rfl⟩
      have h1 := hno e he hg
      rcases (em_ends i hi e he).2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3]
      · exact h1
      · exact h1.symm
    have hclosed : ∀ c k, F c k → (S (rel i (labA (nb c k))) ↔ S (rel i (labC c))) := by
      intro c k hck
      have hg : code F (3 * c + k) = true := by rw [code_pair]; simpa using hck
      have h3 : (3 * (c : ℕ) + k) / 3 = c := by omega
      have key : (∃ e < 75, em (75 * i + e) = 3 * c + k) →
          (S (rel i (labA (nb c k))) ↔ S (rel i (labC c))) := by
        intro he
        have := hedge _ hg he
        rwa [h3] at this
      by_cases hc : rel i (labC c) = 0
      · by_cases ha : rel i (labA (nb c k)) = 0
        · rw [hc, ha]
        · apply key
          have hv := vm_labA (nb c k) (nb c k).2 i hi ha
          have hl := rel_lt i (labA (nb c k))
          obtain ⟨t, ht⟩ := (incA_spec (nb c k) c k).1 rfl
          have hin : inN (3 * (nb c k : ℕ) + t) = 3 * c + k := by
            have h1 : inN (3 * (nb c k : ℕ) + t) / 3 = c := congrArg (fun p => (p.1 : ℕ)) ht
            have h2 : inN (3 * (nb c k : ℕ) + t) % 3 = k := congrArg (fun p => (p.2 : ℕ)) ht
            omega
          rcases em_inc i hi _ hl ha with ⟨_, _, h⟩ | ⟨h, _⟩
          · exact ⟨_, inc_lt _ hl t t.2, by rw [h t t.2, hv, hin]⟩
          · have := (nb c k).2
            omega
      · apply key
        have hv := vm_labC c c.2 i hi hc
        have hl := rel_lt i (labC c)
        rcases em_inc i hi _ hl hc with ⟨h, _⟩ | ⟨_, _, _, h⟩
        · omega
        · exact ⟨_, inc_lt _ hl k k.2, by rw [h k k.2, hv]; omega⟩
    obtain ⟨c', hc', hc0⟩ := outside i hi
    have hall := hF (fun a => S (rel i (labA a))) (fun c => S (rel i (labC c))) hclosed
    have hex : ∃ c : Fin 77, S (rel i (labC c)) := by
      rcases em_inc i hi j hj hj0 with ⟨h1, h2, _⟩ | ⟨h1, h2, h3, _⟩
      · have h4 := hA ⟨_, h1⟩ (by rw [h2]; exact hj0)
        have : 0 < degA nb F ⟨_, h1⟩ := by omega
        obtain ⟨p, hp⟩ := card_pos.1 this
        simp only [mem_filter, mem_univ, true_and] at hp
        refine ⟨p.1, (hclosed _ _ hp.2).1 ?_⟩
        rw [hp.1]
        change S (rel i (labA (vm (50 * i + j))))
        rwa [h2]
      · exact ⟨⟨vm (50 * i + j) - 77, by omega⟩, by rw [h3]; exact hS⟩
    obtain ⟨c, hc⟩ := hex
    have := hall c ⟨c', hc'⟩ hc
    rw [hc0] at this
    exact h0 this
  refine no_hamiltonian (x := x) hd fun S h1 h2 => ?_
  by_cases h0 : S 0
  · obtain ⟨e, he, hxe, h⟩ := hcut (fun j => ¬ S j) (by simpa using h0) h2
    exact ⟨e, he, hxe, fun h' => h (not_congr h')⟩
  · exact hcut S h0 h1

/-- Let `F` be a set of edges of the skeleton that is connected and meets every vertex of `C`.
Then at least four vertices do not have degree two in `F`. -/
theorem three_exceptions
    (hF : ∀ (TA TC : Fin 77 → Prop), (∀ c k, F c k → (TA (nb c k) ↔ TC c)) →
      ∀ c c', TC c → TC c') :
    3 ≤ #{a | degA nb F a ≠ 2} + #{c | degC F c ≠ 2} := by
  have h : ∀ i : Fin 3, ∃ v : Fin 77 ⊕ Fin 77,
      v ∈ (univ.filter fun a => degA nb F a ≠ 2).disjSum (univ.filter fun c => degC F c ≠ 2) ∧
      rel i (v.elim (fun a => labA a.1) fun c => labC c.1) ≠ 0 := by
    intro i
    rcases copy_exception hF i i.2 with ⟨a, h1, h2⟩ | ⟨c, h1, h2⟩
    · exact ⟨.inl a, by simpa using h2, h1⟩
    · exact ⟨.inr c, by simpa using h2, h1⟩
  choose v hv hr using h
  rw [← card_disjSum]
  have := card_le_card_of_injOn (s := (univ : Finset (Fin 3))) v (fun i _ => hv i)
    (fun i _ i' _ h => Fin.ext (rel_unique (hr i) (by rw [h]; exact hr i')))
  simpa using this

end Exceptions

/-! ### Three edge-disjoint paths from every vertex to a root -/

namespace Table

/-- Follow a path that is coded in base 512, from the vertex `v`. The digits are the numbers of
the edges plus one. The result is the list of the edges and the last vertex. -/
def walk : ℕ → ℕ → ℕ → List ℕ × ℕ
  | 0, _, v => ([], v)
  | n + 1, p, v =>
    if p = 0 then ([], v) else
      let g := p % 512 - 1
      let w := if nbN g = v then 77 + g / 3 else if 77 + g / 3 = v then nbN g else 1000
      let r := walk n (p / 512) w
      (g :: r.1, r.2)

/-- Three paths from `v` to the root without a common edge. -/
def fanOK (v : ℕ) (p : ℕ × ℕ × ℕ) : Bool :=
  let r1 := walk 40 p.1 v
  let r2 := walk 40 p.2.1 v
  let r3 := walk 40 p.2.2 v
  r1.2 == 153 && r2.2 == 153 && r3.2 == 153 &&
    (r1.1.all fun g => decide (g < 231)) && (r2.1.all fun g => decide (g < 231)) &&
    (r3.1.all fun g => decide (g < 231)) &&
    (r1.1.all fun g => !r2.1.contains g) && (r1.1.all fun g => !r3.1.contains g) &&
    (r2.1.all fun g => !r3.1.contains g)

/-- Check the paths for the vertices `v, v + 1, …`. -/
def fansOK : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | v, p :: l => fanOK v p && fansOK (v + 1) l

/-- The paths. -/
def fans : List (ℕ × ℕ × ℕ) :=
  [(60410082,4165168727124386384,4131783922058868891),
  (229,60410083,74985379372847103211733797355483832),
  (230,60147428,4162524735170939909),
  (231,4143487996872115746,1083519704103909575679085),
  (4162524734499356738,4131783921387285720,285278547203539881340336412301),
  (15806152311298,1091180901521378752601613,5114900749960879049790108950983739026493423137),
  (4143487991492909582,1091180901521378753132574,19511797904819027136955676845488506414096),
  (15806152311299,1091180901521378753122311,19511797904819027136955676845488506414097),
  (4162524801335825930,4143487991492909583,74431602114940746829817492849306132),
  (4143487991493173778,4162524801335833114,74431602114940746829817492849306131),
  (15878771977750,1086190516041986546869781,283934029063952433890600177190),
  (15878771977752,4143487855129270283,19511797904819027136955676845488506418201),
  (15806151791112,4162524801335825932,5114900749960879049790108950983739026493422108),
  (60295684,1091180884176650199895561,5114900749960879049790108950983774554328677920),
  (15806151802911,4162524801335833115,5114900749960879049790108950983739093061482525),
  (60295686,15878771725353,5114900749960879049790108950983739093732819969),
  (60572708,4143487996871601204,74431602114940746829817492849306647),
  (60572707,15806152331818,283934029063952433890600177189),
  (4162524734499346475,1086190517451908488911919,283934029063952433890600453701),
  (4143487996871599155,4162524805235764792,74431602114940746829817493521718830),
  (15806152331816,15878771992630,19511797904819027136955677021896514232882),
  (15878771992629,1086190517451908488917047,74431602114940746829817565334770251),
  (4143487996871599153,4162524805235775050,74431602114940746829817493522249276),
  (1086190517451908488911920,1091180884000596682896954,74431602114940746829817564796324935),
  (4162524734499346477,1086190517451908488394811,283934029063952433890600451645),
  (15878771722791,1083122364288148627817536,284738327006913098917326116396),
  (1083122364288148627817537,1091180884000596682377795,284738327006913098781769366079),
  (4162524805235764793,284738327006948669492605254206,74431602114940746829817565334769734),
  (4162524805235775049,283934029063952433890600453700,74642443994909552015469511758613576),
  (4133299652495972429,1091874008148023025382488,1344638731845991101156477099613217643423525770941548),
  (1083519704103904196472921,1091874008148023025913449,5129389693626369862199695967152472089475725915),
  (4133299652495972430,1091874008148023025903186,5129389693626369862199695967152472089475725916),
  (4165168793289272405,1083519704103904196472922,19567068838601569603728088253602875097183),
  (4165168793289279589,1083519704103904196737117,19567068838601569603728088253602875097182),
  (15888858006625,284038189312613861749454847072,74642443994909552016174653067027569),
  (15888858006627,1083519704103767832833622,5129389693626369862199695967152472089475730020),
  (4133299652495452243,4165168793289272407,1344638731845991101156477099613217643423525770940519),
  (15767286882383,1091873990803294472676436,1344638731845991101156477099613217643459053606196331),
  (4165168793289279590,4133299652495464042,1344638731845991101156477099613217643423592339000936),
  (15767286882385,15888857754228,1344638731845991101156477099613217643423593010338380),
  (60611183,1083519704103909575164543,19567068838601569603728088253602875097698),
  (60611182,4133299652495992949,74642443994909552016174653067027568),
  (4165168726452792950,284038189312615271671396889210,74642443994909552016174653067304080),
  (1091873990627240955147385,1083519704103909575162494,19567068838601569603728088253674822109315),
  (15888858021505,4133299652495992947,5129389693626369862199695967152648497483544701),
  (15888858021504,284038189312615271671396894338,19567068838601569603728088253675360561302),
  (1083519704103909575162492,1091873990627240955677831,19567068838601569603728088253675360561301),
  (1091873990627240955677829,284038189312615271671396889211,19567068838601569603728088253674822115986),
  (4165168726452792952,284038189312615271671396372102,74642443994909552016174653067302024),
  (15888857751666,1083122364288148627856011,74784059478124758618510570497305719),
  (1091873990627240955678858,1083122364288148627856012,74784059478124758618510436823277198),
  (4165168797189211268,283934029063952433900686480521,74784059478124758618510570497582225),
  (4165168797189221524,283934029063952433900686482575,74784059478124758618510571842118291),
  (4151349245463572120,1083122381808928007735971,5152956033352500779243731569612630325325032119),
  (1088251296602802649908900,1083122381808928008266932,19656967290315631024336744574022790238374),
  (4151349245463572121,1083122381808928008256669,19656967290315631024336744574022790238375),
  (4131783988223754912,1088251296602802649908901,74985379372847103211733797355738794),
  (4131783988223762096,1088251296602802650173096,74985379372847103211733797355738793),
  (15761505082028,285278547896645097926976164523,286046521655453121993003072188),
  (15761505082030,1088251296602666286269601,19656967290315631024336744574022790242479),
  (4151349245463051934,4131783988223754914,5152956033352500779243731569612630325325031090),
  (15836140615322,1083122364464199455029919,5152956033352500779243731569612665853160286902),
  (4131783988223762097,4151349245463063733,5152956033352500779243731569612630391893091507),
  (15836140615324,15761504829631,5152956033352500779243731569612630392564428951),
  (60125370,1088251296602808028600522,74985379372847103211733797355739309),
  (60125369,4151349245463592640,286046521655453121993003072187),
  (4131783921387275457,285278547896646507848918206661,286046521655453121993003348699),
  (1083122364288145937500868,1088251296602808028598473,74985379372847103211733869302750926),
  (15761505096908,4151349245463592638,19656967290315631024336744750430798057160),
  (15761505096907,285278547896646507848918211789,74985379372847103211733869841202913),
  (1088251296602808028598471,1083122364288145938031314,74985379372847103211733869841202912),
  (1083122364288145938031312,285278547896646507848918206662,74985379372847103211733869302757597),
  (4131783921387275459,285278547896646507848917689553,286046521655453121993003346643),
  (15761504827069,1091180884000599372837078,74784059659818502153546814367040194),
  (1083122364288145938032341,1091180884000599372837079,74784059659818502153546680693011673),
  (4131783992123693775,286046521655453121993003346644,74784059659818502153546814367316700),
  (4131783992123704031,286046521655453121993003348698,74784059659818502153546815711852766),
  (30871391233,558684621578945921332025858,9990040527267341894121306544890115284017667),
  (117765,8129931123380742,2618829183979970073492535782903674381013528351236),
  (30871390217,2131212664407519921671,9990040527267341894121306544890115416135688),
  (8129931252609035,8092749717049356,38108980282849662376866556338844739594),
  (8092749983384589,2131212698283942876175,9990040527267341894121306544890115284017166),
  (8092749983385105,558684621578945921332026384,38108980282849662376866556338844739090),
  (2121465851644504974355,2131212698283942876180,145374222880743646151987290721301),
  (31013226519,556129544213461652342314520,145374222880743646151987290721302),
  (8129931252609049,8092749723090459,38108980282849662376866556338844739098),
  (8092749717049372,2131212698283946554909,9990040527267341894121306544890115417447454),
  (30871390240,2131212698283946554911,9990040527267341894121306544856376969266209),
  (118306,8092749993890851,38108980282849662376866556338845003300),
  (31013226021,556129544213497111997327910,554558650515532097442578471),
  (30871391273,31013226026,9990040527267341894121306635211015287235624),
  (8129931122069036,556129544935377146322902571,145374222880743646151987431242285),
  (2121465854398258767406,2131212664063665395247,38108980282849662376866593175581258800),
  (8092749993889842,2131212700280716825649,38108980282849662376866556683120041011),
  (31013226548,8092749993889846,38108980282849662376866593175714950709),
  (8129931260226103,2121465854398258767416,145374222880743646151987431242809),
  (2131212664063665396283,2121465854398258766396,38108980282849662376866593451529756730),
  (2131212664063665396285,556129544935377421471609406,554558650515532097442579007),
  (8129931122069056,2115473367750290288706,145786023427539506576265915432513),
  (2131212664063665395269,554558650515532097442579011,556129544935377146061820484),
  (2131212700280711574086,556129544935377146322903111,145374222880743646151987432294472),
  (8129931260226123,2121465854398258766410,145374222880743646151987432294473),
  (8072850883781196,559039492171787788995833933,2626247523136701369446244335182065709811571669070),
  (30795482192,8135095170164817,688455030705147443792116275001967433432844643617777743),
  (8072850883780180,2132566388287684516946,2626247523136701369446244335182065709811703787091),
  (8135095299393110,2116249422077671548503,10018339245364003637108781185844672049757781),
  (2116249422077937883736,2132566422164107471450,2626247523136701369446244335182065709811571668569),
  (2116249422077937884252,559039492171787788995834459,10018339245364003637108781185844672049757277),
  (2132566422164107471455,554762088501198948729403998,38216931325393690632281422370318115424),
  (31032925794,145427552928058297180261226687587,38216931325393690632281422370318115425),
  (8135095299393124,2116249422077677589606,10018339245364003637108781185844672049757285),
  (2116249422077671548519,2132566422164111150184,2626247523136701369446244335182065709811705098857),
  (8072850883780203,2132566422164111150186,2626247523136701369446244335182065676073256917612),
  (118381,2116249422077948389998,10018339245364003637108781185844672050021487),
  (31032925296,554558650515532097462277746,146062616168211697296744132427889),
  (31032925301,8072850883781236,2626247523136701369446244335182156030711574887027),
  (8135095168853111,145427552928059019095755207275638,38216931325393690632281422370458636408),
  (2132566387943829990522,554762088501201702483197049,10018339245364003637108781185881508786276987),
  (2116249422077948388989,559039483201147369307049596,10018339245364003637108781185881784734773886),
  (31032925823,2116249422077948388993,10018339245364003637108781185881508919968896),
  (8135095307010178,554762088501201702483197059,38216931325393690632281422370458636932),
  (2132566387943829991558,554762088501201702483196039,10018339245364003637108781185881784734774917),
  (2132566387943829991560,554558650515532097462278282,146062616168212419177053606709385),
  (8135095168853131,2115473367750290288781,38289438452799876412677342689564365964),
  (2132566387943829990544,145786023427557718781591119272078,145427552928059019095754946193551),
  (2132566424160876169361,145427552928059019095755207276178,38216931325393690632281422370459688595),
  (8135095307010198,554762088501201702483196053,38216931325393690632281422370459688596),
  (8108103995046039,554558659486171139960817304,10064367252641603084460413221899668602048153),
  (30929962139,8069890472771228,2638313489076480398972790563641666726015312150170),
  (8108103995045023,2115473368094139560605,10064367252641603084460413221899668734166174),
  (8069890601999521,2125490813677082590370,38392514238897716844407704246138262688),
  (2125490813677348925603,2115473401970562515109,10064367252641603084460413221899668602047652),
  (2125490813677348926119,554558659486171139960817830,38392514238897716844407704246138262184),
  (2115473401970562515114,557184663860634956888625321,146455819087591998460417572960427),
  (30784189613,146455819087591998460417572960428,146062616523082290103152141222574),
  (8069890601999535,2125490813677088631473,38392514238897716844407704246138262192),
  (2125490813677082590386,2115473401970566193843,10064367252641603084460413221899668735477940),
  (8108103995045046,2115473401970566193845,10064367252641603084460413221865930287296695),
  (117432,2125490813677359431865,38392514238897716844407704246138526394),
  (30784189115,558684612608306878892584125,146062616523082290138611796235964),
  (30784189120,8108103995046079,10064367252641603084460413312220568605266110),
  (8069890471459522,146062616523083012018646121810625,146455819087591998460417713481411),
  (2115473367750285034181,557184663860637710642418372,38392514238897716844407741082874781894),
  (2125490813677359430856,554558650515530720272032967,38392514238897716844407741358823278793),
  (30784189642,2125490813677359430860,38392514238897716844407741083008473803),
  (8069890609616589,557184663860637710642418382,146455819087591998460417713481935),
  (2115473367750285035217,557184663860637710642417362,38392514238897716844407741358823279824),
  (2115473367750285035219,558684612608306878892584661,146062616523083012018921270517460),
  (8069890471459542,2131212664063670650072,38289438545827073102615899550868417239),
  (2115473367750285034203,558684612608306878892584665,146062616523083012018645860728538),
  (2115473403967331213020,146062616523083012018646121811165,146455819087591998460417714533598),
  (8069890609616609,557184663860637710642417376,146455819087591998460417714533599),
  (117475,117988,2132566388287685828834),
  (0,0,0)]









theorem fans_length : fans.length = 154 := by decide +kernel

theorem fans_ok : fansOK 0 fans = true := by decide +kernel

theorem fansOK_get : ∀ (l : List (ℕ × ℕ × ℕ)) (v i : ℕ) (hi : i < l.length),
    fansOK v l = true → fanOK (v + i) l[i] = true
  | p :: l, v, 0, _, h => by
    simp only [fansOK, Bool.and_eq_true] at h
    simpa using h.1
  | p :: l, v, i + 1, hi, h => by
    simp only [fansOK, Bool.and_eq_true] at h
    have := fansOK_get l (v + 1) i (by simpa using hi) h.2
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem walk_crossing (X : ℕ → Prop) : ∀ n p v, (walk n p v).2 = 153 → ¬ (X v ↔ X 153) →
    ∃ g ∈ (walk n p v).1, ¬ (X (nbN g) ↔ X (77 + g / 3))
  | 0, p, v, h, hX => by
    simp only [walk] at h
    subst h
    exact absurd Iff.rfl hX
  | n + 1, p, v, h, hX => by
    by_cases hp : p = 0
    · simp only [walk, hp, ite_true] at h
      subst h
      exact absurd Iff.rfl hX
    simp only [walk, hp, ite_false] at h ⊢
    by_cases hcross : X (nbN (p % 512 - 1)) ↔ X (77 + (p % 512 - 1) / 3)
    · have rec1 := walk_crossing X n _ _ h
      by_cases h1 : nbN (p % 512 - 1) = v
      · simp only [h1, ite_true] at rec1 ⊢
        rw [h1] at hcross
        obtain ⟨g, hg, hg'⟩ := rec1 fun h' => hX (hcross.trans h')
        exact ⟨g, List.mem_cons_of_mem _ hg, hg'⟩
      · by_cases h2 : 77 + (p % 512 - 1) / 3 = v
        · simp only [h1, h2, ite_true, ite_false] at rec1 ⊢
          rw [h2] at hcross
          obtain ⟨g, hg, hg'⟩ := rec1 fun h' => hX (hcross.symm.trans h')
          exact ⟨g, List.mem_cons_of_mem _ hg, hg'⟩
        · exfalso
          simp only [h1, h2, ite_false] at h
          rcases n with _ | n
          · simp [walk] at h
          · have hbad : ∀ m q, (walk m q 1000).2 = 1000 := by
              intro m
              induction m with
              | zero => intro q; rfl
              | succ m ih =>
                intro q
                by_cases hq : q = 0
                · simp [walk, hq]
                · have e1 : nbN (q % 512 - 1) ≠ 1000 := by
                    have : nbN (q % 512 - 1) < 256 := Nat.mod_lt _ (by norm_num)
                    omega
                  have e2 : 77 + (q % 512 - 1) / 3 ≠ 1000 := by omega
                  simp only [walk, hq, e1, e2, ite_false]
                  exact ih _
            rw [hbad] at h
            omega
    · exact ⟨_, List.mem_cons_self, hcross⟩

end Table

/-- The edge with number `g`. -/
def edge (g : ℕ) (hg : g < 231) : Fin 77 × Fin 3 := (⟨g / 3, by omega⟩, ⟨g % 3, by omega⟩)

theorem edge_ne {g g' : ℕ} (h : g ≠ g') (hg : g < 231) (hg' : g' < 231) :
    edge g hg ≠ edge g' hg' := by
  intro heq
  simp only [edge, Prod.mk.injEq, Fin.mk.injEq] at heq
  omega

/-- Three different elements with a property. -/
theorem three_le_card {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : P a) (hb : P b) (hc : P c) :
    3 ≤ #{p | P p} := by
  classical
  rw [← card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
  refine card_le_card fun p hp => mem_filter.2 ⟨mem_univ _, ?_⟩
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

/-- **The skeleton is 3-edge-connected.** Every cut contains three different edges. -/
theorem three_crossing (XA XC : Fin 77 → Prop)
    [DecidablePred fun p : Fin 77 × Fin 3 => ¬ (XA (nb p.1 p.2) ↔ XC p.1)]
    (h1 : (∃ a, XA a) ∨ ∃ c, XC c) (h2 : (∃ a, ¬ XA a) ∨ ∃ c, ¬ XC c) :
    3 ≤ #{p : Fin 77 × Fin 3 | ¬ (XA (nb p.1 p.2) ↔ XC p.1)} := by
  set X : ℕ → Prop := fun v => if h : v < 77 then XA ⟨v, h⟩ else
    if h : v - 77 < 77 then XC ⟨v - 77, h⟩ else False with hXdef
  have hXA : ∀ a : Fin 77, X a ↔ XA a := by intro a; simp [hXdef]
  have hXC : ∀ c : Fin 77, X (77 + c) ↔ XC c := by intro c; simp [hXdef]
  have hv : ∃ v < 154, ¬ (X v ↔ X 153) := by
    by_contra hno
    push Not at hno
    have hA : ∀ a : Fin 77, XA a ↔ X 153 := fun a => (hXA a).symm.trans (hno a (by omega))
    have hC : ∀ c : Fin 77, XC c ↔ X 153 := fun c => (hXC c).symm.trans (hno _ (by omega))
    simp only [hA, hC] at h1 h2
    rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases h2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2 h1
  obtain ⟨v, hv, hX⟩ := hv
  have hf := fansOK_get fans 0 v (by rw [fans_length]; exact hv) fans_ok
  rw [Nat.zero_add] at hf
  simp only [fanOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, l1⟩, l2⟩, l3⟩, d12⟩, d13⟩, d23⟩ := hf
  obtain ⟨g1, m1, c1⟩ := walk_crossing X _ _ _ e1 hX
  obtain ⟨g2, m2, c2⟩ := walk_crossing X _ _ _ e2 hX
  obtain ⟨g3, m3, c3⟩ := walk_crossing X _ _ _ e3 hX
  have b1 := l1 _ m1
  have b2 := l2 _ m2
  have b3 := l3 _ m3
  have n12 : g1 ≠ g2 := fun h => d12 g1 m1 (h ▸ m2)
  have n13 : g1 ≠ g3 := fun h => d13 g1 m1 (h ▸ m3)
  have n23 : g2 ≠ g3 := fun h => d23 g2 m2 (h ▸ m3)
  clear e1 e2 e3 l1 l2 l3 d12 d13 d23 m1 m2 m3
  have key : ∀ g (hg : g < 231), ¬ (X (nbN g) ↔ X (77 + g / 3)) →
      ¬ (XA (nb (edge g hg).1 (edge g hg).2) ↔ XC (edge g hg).1) := by
    intro g hg hc
    rw [← hXA, ← hXC]
    have : ((nb (edge g hg).1 (edge g hg).2 : Fin 77) : ℕ) = nbN g := by
      change nbN (3 * (g / 3) + g % 3) = nbN g
      congr 1
      omega
    rw [this]
    exact hc
  exact three_le_card _ (edge_ne n12 b1 b2) (edge_ne n13 b1 b3) (edge_ne n23 b2 b3)
    (key g1 b1 c1) (key g2 b2 c2) (key g3 b3 c3)

end ConnectedEdgePartitions
