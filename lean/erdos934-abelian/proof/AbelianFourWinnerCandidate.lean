/-
Degree-four maximal examples, two graph-isomorphism classes.
UNCOMPILED candidate. Exact 9 existing winners from the degree4 receipt
EE48CC7BF8DFD1A184C96053EA36F55B186F4E96002E726052FA392400832412.
Only 9 stored unit orbit witnesses and 2 small 8x21 DP tables are projected,
not a renewed graph census. Old closed 7-walk counts 86/84 are retained.
-/
import AbelianSixMainCandidate
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

namespace Erdos934.AbelianSix
abbrev Cyclic21 := ZMod 21
abbrev PairCode := ℕ × ℕ
def pair21 (t : PairCode) : Fin 2 → Cyclic21 := fun i => if i=0 then t.1 else t.2
def gen21 (t : PairCode) : Finset Cyclic21 := signedFinK (pair21 t)
abbrev graph21 (t : PairCode) : SimpleGraph Cyclic21 := SimpleGraph.addCayley (gen21 t : Set Cyclic21)
def rep21A : PairCode := (1,6)
def rep21B : PairCode := (1,8)
def winning21 : List PairCode := [(1,6),(2,9),(3,10),(3,4),(5,9),(6,8),(1,8),(2,5),(4,10)]

def multiplyEquiv21 (k l : Cyclic21) (hk : k*l=1) : Cyclic21 ≃+ Cyclic21 where
  toFun x := k*x
  invFun x := l*x
  left_inv x := by
    change l * (k*x) = x
    rw [←mul_assoc,mul_comm l k,hk,one_mul]
  right_inv x := by
    change k * (l*x) = x
    rw [←mul_assoc,hk,one_mul]
  map_add' := mul_add k

def orbitIso21 (a b : PairCode) (k l : Cyclic21) (hk : k*l=1)
    (hs : (gen21 a).image (fun x => k*x) = gen21 b) :
    graph21 a ≃g graph21 b := by
  let e := multiplyEquiv21 k l hk
  have he : e '' (gen21 a : Set Cyclic21) = (gen21 b : Set Cyclic21) := by
    rw [←Finset.coe_image]
    change ((gen21 a).image (fun x => k*x) : Set Cyclic21) = (gen21 b : Set Cyclic21)
    rw [hs]
  change SimpleGraph.addCayley (gen21 a : Set Cyclic21) ≃g SimpleGraph.addCayley (gen21 b : Set Cyclic21)
  rw [← he]
  exact native_cayley_iso e (gen21 a : Set Cyclic21)

theorem listed_winner21_iso (t : PairCode) (ht : t∈winning21) :
    Nonempty (graph21 rep21A ≃g graph21 t) ∨ Nonempty (graph21 rep21B ≃g graph21 t) := by
  simp only [winning21,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨orbitIso21 (1,6) (1,6) 1 1 (by decide) (by decide)⟩
  · exact Or.inl ⟨orbitIso21 (1,6) (2,9) 2 11 (by decide) (by decide)⟩
  · exact Or.inl ⟨orbitIso21 (1,6) (3,10) 10 19 (by decide) (by decide)⟩
  · exact Or.inl ⟨orbitIso21 (1,6) (3,4) 4 16 (by decide) (by decide)⟩
  · exact Or.inl ⟨orbitIso21 (1,6) (5,9) 5 17 (by decide) (by decide)⟩
  · exact Or.inl ⟨orbitIso21 (1,6) (6,8) 8 8 (by decide) (by decide)⟩
  · exact Or.inr ⟨orbitIso21 (1,8) (1,8) 1 1 (by decide) (by decide)⟩
  · exact Or.inr ⟨orbitIso21 (1,8) (2,5) 2 11 (by decide) (by decide)⟩
  · exact Or.inr ⟨orbitIso21 (1,8) (4,10) 4 16 (by decide) (by decide)⟩

theorem gen21_neg_closed (t : PairCode) :
    ∀ x∈(gen21 t : Set Cyclic21), -x∈(gen21 t : Set Cyclic21) := by
  change ∀ x∈(signedFinK (pair21 t) : Set Cyclic21), -x∈(signedFinK (pair21 t) : Set Cyclic21)
  rw [signedFinK_coe]
  rintro x ⟨i,rfl|rfl⟩
  · exact ⟨i,Or.inr rfl⟩
  · exact ⟨i,Or.inl (neg_neg _)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem rep21A_points : ∀ (i j : Fin 2) (x : Cyclic21), PointK (pair21 rep21A) i j x := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem rep21B_points : ∀ (i j : Fin 2) (x : Cyclic21), PointK (pair21 rep21B) i j x := by decide

theorem rep21A_line_bound : ∀ e f : (graph21 rep21A).edgeSet,
    (graph21 rep21A).lineGraph.edist e f≤3 := by
  apply covers_imp_native_line_bound (by decide) (gen21_neg_closed rep21A)
  change Covers (signedFinK (pair21 rep21A) : Set Cyclic21)
  rw [signedFinK_coe]
  exact (pointK_all_iff_covers _).mp rep21A_points
theorem rep21B_line_bound : ∀ e f : (graph21 rep21B).edgeSet,
    (graph21 rep21B).lineGraph.edist e f≤3 := by
  apply covers_imp_native_line_bound (by decide) (gen21_neg_closed rep21B)
  change Covers (signedFinK (pair21 rep21B) : Set Cyclic21)
  rw [signedFinK_coe]
  exact (pointK_all_iff_covers _).mp rep21B_points

theorem graph21_connected (t : PairCode) (h0 : 0 ∉ gen21 t) (h1 : 1 ∈ gen21 t) :
    (graph21 t).Connected := by
  have step (x : Cyclic21) : (graph21 t).Adj x (x+1) := by
    apply (cayley_difference h0 (gen21_neg_closed t)).mpr
    rw [show x+1-x=1 by abel]; exact h1
  have iter (k : ℕ) : (graph21 t).Reachable 0 (k:Cyclic21) := by
    induction k with
    | zero => simp
    | succ k ih => simpa [Nat.cast_succ] using ih.trans (step (k:Cyclic21)).reachable
  have reach : ∀ x : Cyclic21, (graph21 t).Reachable 0 x := by
    intro x; simpa using iter x.val
  exact SimpleGraph.Connected.mk (fun x y => (reach x).symm.trans (reach y))

theorem rep21A_connected : (graph21 rep21A).Connected := graph21_connected rep21A (by decide) (by decide)
theorem rep21B_connected : (graph21 rep21B).Connected := graph21_connected rep21B (by decide) (by decide)
theorem rep21A_gen_card : (gen21 rep21A).card = 4 := by decide
theorem rep21B_gen_card : (gen21 rep21B).card = 4 := by decide
theorem rep21A_degree (v : Cyclic21) : (graph21 rep21A).degree v = 4 := by
  simpa [rep21A_gen_card] using cayley_degree (gen21 rep21A) (by decide) (gen21_neg_closed rep21A) v
theorem rep21B_degree (v : Cyclic21) : (graph21 rep21B).degree v = 4 := by
  simpa [rep21B_gen_card] using cayley_degree (gen21 rep21B) (by decide) (gen21_neg_closed rep21B) v
theorem rep21A_edges : (graph21 rep21A).edgeFinset.card = 42 := by
  have h := cayley_twice_edges (gen21 rep21A) (by decide) (gen21_neg_closed rep21A)
  change 2*(graph21 rep21A).edgeFinset.card = Fintype.card Cyclic21 * (gen21 rep21A).card at h
  rw [rep21A_gen_card,ZMod.card] at h
  omega
theorem rep21B_edges : (graph21 rep21B).edgeFinset.card = 42 := by
  have h := cayley_twice_edges (gen21 rep21B) (by decide) (gen21_neg_closed rep21B)
  change 2*(graph21 rep21B).edgeFinset.card = Fintype.card Cyclic21 * (gen21 rep21B).card at h
  rw [rep21B_gen_card,ZMod.card] at h
  omega

/-- Actual adjacency matrix invariant under any native graph isomorphism,
    by reindexing the finite sum at each power. No Cayley-specific iso
    assumption; arbitrary vertex bijection is permitted. -/
theorem iso_matrix_power {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (n : ℕ) (u v : V) :
    (G.adjMatrix ℕ ^ n) u v = (H.adjMatrix ℕ ^ n) (e u) (e v) := by
  induction n generalizing u v with
  | zero => simp [Matrix.one_apply,e.injective.eq_iff]
  | succ n ih =>
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply]
    refine Fintype.sum_equiv e.toEquiv _ _ ?_
    intro x
    rw [ih x v]
    have h : H.Adj (e u) (e x) ↔ G.Adj u x := e.map_rel_iff
    simp [SimpleGraph.adjMatrix,h]

/-- Small certificate tables of closed-walk recurrence from prior proof,
    checked against the actual native adjacency matrix, rather than an
    external trace result. -/
def dpA : List (List ℕ) := [[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,1],[4,0,1,0,0,2,0,2,0,1,0,0,1,0,2,0,2,0,0,1,0],[0,9,0,2,3,0,9,0,6,0,3,3,0,6,0,9,0,3,2,0,9],[36,0,20,5,5,24,0,30,0,20,6,6,20,0,30,0,24,5,5,20,0],[0,110,10,50,55,11,110,0,100,11,55,55,11,100,0,110,11,55,50,10,110],[440,21,315,126,126,330,22,420,21,315,132,132,315,21,420,22,330,126,126,315,21],[86,1505,294,882,903,301,1505,85,1470,301,903,903,301,1470,85,1505,301,903,882,294,1505]]
def dpB : List (List ℕ) := [[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,1],[4,0,1,0,0,1,0,2,0,2,0,0,2,0,2,0,1,0,0,1,0],[0,9,0,2,3,0,6,0,9,0,3,3,0,9,0,6,0,3,2,0,9],[36,0,20,6,5,20,0,30,0,24,5,5,24,0,30,0,20,5,6,20,0],[0,110,11,50,55,11,100,0,110,10,55,55,10,110,0,100,11,55,50,11,110],[440,21,315,132,126,315,22,420,21,330,126,126,330,21,420,22,315,126,132,315,21],[84,1505,301,882,903,301,1470,86,1505,294,903,903,294,1505,86,1470,301,903,882,301,1505]]
def dp (T : List (List ℕ)) (k : Fin 8) (x : Cyclic21) : ℕ :=
  (T.getD k.val []).getD x.val 0

private theorem dpA0 : ∀ x, dp dpA 0 x = (1 : Matrix Cyclic21 Cyclic21 ℕ) x 0 := by decide
private theorem dpB0 : ∀ x, dp dpB 0 x = (1 : Matrix Cyclic21 Cyclic21 ℕ) x 0 := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem dpAstep : ∀ (k : Fin 7) x, dp dpA k.succ x =
    ∑ y : Cyclic21, (graph21 rep21A).adjMatrix ℕ x y * dp dpA k.castSucc y := by
  intro k; fin_cases k <;> decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem dpBstep : ∀ (k : Fin 7) x, dp dpB k.succ x =
    ∑ y : Cyclic21, (graph21 rep21B).adjMatrix ℕ x y * dp dpB k.castSucc y := by
  intro k; fin_cases k <;> decide

theorem dp_matrix (G : SimpleGraph Cyclic21) [DecidableRel G.Adj] (T : List (List ℕ))
    (hz : ∀ x, dp T 0 x = (1 : Matrix Cyclic21 Cyclic21 ℕ) x 0)
    (hs : ∀ (k : Fin 7) x, dp T k.succ x =
      ∑ y : Cyclic21, G.adjMatrix ℕ x y * dp T k.castSucc y) (k : Fin 8) (x : Cyclic21) :
    dp T k x = (G.adjMatrix ℕ ^ k.val) x 0 := by
  have hall : ∀ (j : ℕ) (hj : j<8) (v : Cyclic21),
      dp T ⟨j,hj⟩ v = (G.adjMatrix ℕ ^ j) v 0 := by
    intro j
    induction j with
    | zero => intro hj v; simpa using hz v
    | succ j ih =>
      intro hj v
      have hk : j<7 := by omega
      calc
        _ = ∑ y : Cyclic21, G.adjMatrix ℕ v y * dp T (⟨j,hk⟩ : Fin 7).castSucc y := hs ⟨j,hk⟩ v
        _ = ∑ y : Cyclic21, G.adjMatrix ℕ v y * (G.adjMatrix ℕ ^ j) y 0 := by
          apply Finset.sum_congr rfl
          intro y _
          have he : dp T (⟨j,hk⟩ : Fin 7).castSucc y = (G.adjMatrix ℕ ^ j) y 0 := by
            change dp T ⟨j,by omega⟩ y = (G.adjMatrix ℕ ^ j) y 0
            exact ih (by omega) y
          exact congrArg (fun z => G.adjMatrix ℕ v y * z) he
        _ = _ := by rw [pow_succ',Matrix.mul_apply]
  exact hall k.val k.isLt x

theorem rep21A_root7 : ((graph21 rep21A).adjMatrix ℕ ^ 7) 0 0 = 86 := by
  calc
    _ = dp dpA 7 0 := (dp_matrix (graph21 rep21A) dpA dpA0 dpAstep 7 0).symm
    _ = 86 := by decide
theorem rep21B_root7 : ((graph21 rep21B).adjMatrix ℕ ^ 7) 0 0 = 84 := by
  calc
    _ = dp dpB 7 0 := (dp_matrix (graph21 rep21B) dpB dpB0 dpBstep 7 0).symm
    _ = 84 := by decide

/-- Every translation is an actual graph automorphism; this transfers
    the rooted count to all vertices without calculating a new walk census. -/
def translate21 (t : PairCode) (h0 : 0∉gen21 t) (z : Cyclic21) :
    graph21 t ≃g graph21 t :=
  { toEquiv :=
      { toFun := fun x => x+z
        invFun := fun x => x-z
        left_inv := by intro x; change (x+z)-z=x; abel
        right_inv := by intro x; change (x-z)+z=x; abel }
    map_rel_iff' := by
      intro u v
      change (graph21 t).Adj (u+z) (v+z) ↔ (graph21 t).Adj u v
      rw [cayley_difference h0 (gen21_neg_closed t),
        cayley_difference h0 (gen21_neg_closed t)]
      rw [show v+z-(u+z) = v-u by abel] }

theorem degree4_representatives_noniso : ¬ Nonempty (graph21 rep21A ≃g graph21 rep21B) := by
  rintro ⟨e⟩
  have h₁ := iso_matrix_power e 7 0 0
  have h₂ := iso_matrix_power (translate21 rep21B (by decide) (e 0)) 7 0 0
  have h₂' : ((graph21 rep21B).adjMatrix ℕ ^ 7) 0 0 =
      ((graph21 rep21B).adjMatrix ℕ ^ 7) (e 0) (e 0) := by simpa [translate21] using h₂
  have h := h₁.trans h₂'.symm
  rw [rep21A_root7,rep21B_root7] at h
  norm_num at h

#print axioms listed_winner21_iso
#print axioms rep21A_root7
#print axioms rep21B_root7
#print axioms degree4_representatives_noniso
end Erdos934.AbelianSix
