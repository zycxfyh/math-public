/- Native original integer nowhere-zero 3-flow consumer, UNCOMPILED.
   Realizes the forward modular-to-integer direction of classical Tutte equivalence on finite simple graphs. -/
import P074IntegerCycle
import P074OrientedFlow
namespace P074
open Finset SimpleGraph
open scoped BigOperators
section
open scoped Classical
variable {V : Type*} [Fintype V]

def signedLift (z : Three) : ℤ := if z=0 then 0 else if z=1 then 1 else -1

theorem signedLift_cast (z : Three) : (signedLift z : Three)=z := by
  have h : ∀ z : Three,(signedLift z : Three)=z := by decide +kernel
  exact h z
theorem signedLift_neg (z : Three) : signedLift (-z)= -signedLift z := by
  have h : ∀ z : Three,signedLift (-z)= -signedLift z := by decide +kernel
  exact h z
theorem signedLift_bounds (z : Three) : -1≤signedLift z ∧ signedLift z≤1 := by
  have h : ∀ z : Three,-1≤signedLift z ∧ signedLift z≤1 := by decide +kernel
  exact h z
theorem signedLift_zero (z : Three) : signedLift z=0 ↔ z=0 := by
  have h : ∀ z : Three,signedLift z=0 ↔ z=0 := by decide +kernel
  exact h z

/-- Integer skew convention: every unordered edge has nonzero value with
   absolute value at most two; signed divergence is zero in ℤ, not merely mod3. -/
def IntNZ3Skew (G : SimpleGraph V) : Prop :=
  ∃ f : IntAssignment V,IntSkew f ∧ (∀ v,intDiv f v=0) ∧
    (∀ v w,(f v w≠0 ↔ G.Adj v w) ∧ -2≤f v w ∧ f v w≤2)

theorem mod3_to_integer_nz3 (G : SimpleGraph V) (f : Assignment V) (hf : Skew f)
    (hfs : SupportedOn G Finset.univ f)
    (hdiv : ∀ v,divOn Finset.univ f v=0) : IntNZ3Skew G := by
  classical
  let p : IntAssignment V := fun v w=>signedLift (f v w)
  have hp : IntSkew p := by
    intro v w
    change signedLift (f w v)= -signedLift (f v w)
    rw [hf v w,signedLift_neg]
  have hpn : ∀ v w,-1≤p v w ∧ p v w≤1 := fun v w=>signedLift_bounds _
  have hpmod : ∀ v,(intDiv p v : Three)=0 := by
    intro v
    unfold intDiv
    rw [Int.cast_sum]
    simp only [p,signedLift_cast]
    exact hdiv v
  obtain ⟨g,hg,hgd,hgs⟩ := finite_rounding_of_unit_correction p hp hpn
    (fun x hx _ hd hNE=>fractional_unit_correction x hx
      (fun v=>by rw [hd v]; exact hpmod v) hNE)
  refine ⟨g,hg,hgd,?_⟩
  intro v w
  have hzero : g v w=0 ↔ f v w=0 :=
    (hgs v w).1.trans (signedLift_zero _)
  have hnot : g v w≠0 ↔ f v w≠0 := not_congr hzero
  exact ⟨hnot.trans (by simpa using hfs v w),(hgs v w).2⟩

/-- Literal fixed orientation with integer labels and exact integer balance. -/
def IntegerNZ3On (A : V→V→Prop) : Prop :=
  ∃ g : IntAssignment V,(∀ v w,g v w≠0 ↔ A v w) ∧
    (∀ v w,-2≤g v w ∧ g v w≤2) ∧
    ∀ v,(∑ w : V,g v w)-(∑ w : V,g w v)=0

theorem int_skew_to_oriented (G : SimpleGraph V) (A : V→V→Prop)
    (hA : ExactOrientation G Finset.univ A) (h : IntNZ3Skew G) :
    IntegerNZ3On A := by
  classical
  obtain ⟨f,hf,hdiv,hfs⟩ := h
  let g : IntAssignment V := fun v w=>if A v w then f v w else 0
  have hadj : ∀ v w,(A v w ∨ A w v) ↔ G.Adj v w := fun v w=>by simpa using hA.1 v w
  refine ⟨g,?_,?_,?_⟩
  · intro v w
    by_cases ha:A v w
    · have hn := (hfs v w).1.mpr ((hadj v w).mp (Or.inl ha))
      simp [g,ha,hn]
    · simp [g,ha]
  · intro v w
    by_cases ha:A v w
    · simpa [g,ha] using (hfs v w).2
    · simp [g,ha]
  · intro v
    have hd : ∀ v w,g v w-g w v=f v w := by
      intro v w
      by_cases h1:A v w
      · have h2 : ¬A w v := fun h=>hA.2 v w ⟨h1,h⟩
        simp [g,h1,h2]
      · by_cases h2:A w v
        · simp [g,h1,h2,hf v w]
        · have hf0 : f v w=0 := by
            by_contra hn
            exact ((hadj v w).mpr ((hfs v w).1.mp hn)).elim h1 h2
          simp [g,h1,h2,hf0]
    rw [←Finset.sum_sub_distrib]
    simpa only [hd,intDiv] using hdiv v

theorem order_ge55_integer_nz3 (G : SimpleGraph V) (hc : NoClaw G)
    (h2 : NoTwoTriangles G) (hδ : ∀ v,3≤G.degree v) (h55 : 55≤Fintype.card V) :
    ∃ A,ExactOrientation G Finset.univ A ∧ IntegerNZ3On A := by
  have hZ := order_ge55_boundary_connected G hc h2 hδ h55
  obtain ⟨f,hf,hfs,hdiv⟩ := hZ (fun _=>0) (by simp)
  have hI := mod3_to_integer_nz3 G f hf hfs (fun v=>hdiv v (Finset.mem_univ _))
  obtain ⟨A,hA⟩ := orientation_exists G (Finset.univ : Finset V)
  exact ⟨A,hA,int_skew_to_oriented G A hA hI⟩

end

/-- K3,3 with all initial directions left-to-right: this is a mod3
   circulation but NOT an integer balanced assignment. One matching of
   weights -2 and the other edges +1 gives an exact integer 3-flow. -/
def k33Raw (i j : Fin 6) : ℤ :=
  if (i.val < 3) ∧ (3 ≤ j.val) then 1 else if (j.val < 3) ∧ (3 ≤ i.val) then -1 else 0
def k33Lift (i j : Fin 6) : ℤ :=
  if (i.val < 3) ∧ (3 ≤ j.val) then (if i.val+3=j.val then -2 else 1)
  else if (j.val < 3) ∧ (3 ≤ i.val) then (if j.val+3=i.val then 2 else -1) else 0
theorem k33_raw_mod_not_int :
    (∀ v : Fin 6,(intDiv k33Raw v : Three)=0) ∧ intDiv k33Raw 0=3 :=
  by decide +kernel
theorem k33_integer_control :
    IntSkew k33Lift ∧ (∀ v,intDiv k33Lift v=0) ∧
      (∀ v w,(k33Lift v w : Three)=(k33Raw v w : Three) ∧
        (k33Lift v w=0 ↔ k33Raw v w=0) ∧ -2≤k33Lift v w ∧ k33Lift v w≤2) := by
  unfold IntSkew
  decide +kernel

#print axioms mod3_to_integer_nz3
#print axioms int_skew_to_oriented
#print axioms order_ge55_integer_nz3
#print axioms k33_raw_mod_not_int
#print axioms k33_integer_control
end P074