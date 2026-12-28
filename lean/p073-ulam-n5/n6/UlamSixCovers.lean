import UlamSixSemantic
namespace UlamSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cylAt (i : Fin 15) : List Global := coverSets[i.val]?.getD []
def ballAt (i : Fin 26) : List Global := coverSets[15+i.val]?.getD []
def catAt (i : Fin 16) : List Global := catalogue[i.val]?.getD []
def quadAt (i : Fin 15) : Quad := cylinderTuples[i.val]?.getD (0,0,0,0)
def centerAt (i : Fin 26) : Global := radiusCenters[i.val]?.getD 0

theorem cover_length : coverSets.length=57 := by decide
theorem cat_card : ∀ i : Fin 16, (catAt i).toFinset.card =24 := by decide
theorem spread_cover : ∀ i : Fin 57,
    (∃ j : Fin 15, coverSets[i.val]?.getD [] = cylAt j) ∨
    (∃ j : Fin 26, coverSets[i.val]?.getD [] = ballAt j) ∨
    (∃ j : Fin 16, coverSets[i.val]?.getD [] = catAt j) := by decide

def before4Check (v : Global) (t : Quad) : Bool :=
  decide (pos6 v t.1 < pos6 v t.2.1 ∧ pos6 v t.2.1 < pos6 v t.2.2.1 ∧ pos6 v t.2.2.1 < pos6 v t.2.2.2)

theorem cylinder_checked : ∀ i : Fin 15, (cylAt i).all (fun a => before4Check a (quadAt i)) = true := by decide
theorem ball_checked : ∀ i : Fin 26, (ballAt i).all (fun a => check5 (perm6 a) (perm6 (centerAt i))) = true := by decide

theorem cylinder_member (i : Fin 15) (v : Global) (h : v ∈ cylAt i) :
    let t := quadAt i
    Before4 (allPerms v) t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  have hh : before4Check v (quadAt i)=true := List.all_eq_true.mp (cylinder_checked i) v h
  simp only [before4Check,decide_eq_true_eq] at hh
  exact hh

theorem ball_member (i : Fin 26) (v : Global) (h : v ∈ ballAt i) :
    Near5 (allPerms v) (allPerms (centerAt i)) :=
  (check5_exact _ _).mp (List.all_eq_true.mp (ball_checked i) v h)

noncomputable def nativeRow (i : Fin 16) : Finset Perm6 := (catAt i).toFinset.map allPerms.toEmbedding
theorem nativeRow_card (i : Fin 16) : (nativeRow i).card =24 := by
  simp [nativeRow,cat_card]
end UlamSix

