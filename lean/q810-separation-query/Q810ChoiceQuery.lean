import Q810ChoiceCount
import Q810Restriction

namespace Q810
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- One sorted unordered pair, with precisely the specified retained set. -/
def queryWithOther (u w : V) (h : u ≠ w) (T : Finset V)
    (hu : u ∈ T) (hw : w ∈ T) : Query V :=
  if hlt : u < w then ⟨(u,w,T),hlt,hu,hw⟩
  else ⟨(w,u,T),lt_of_le_of_ne (le_of_not_gt hlt) h.symm,hw,hu⟩

theorem queryWithOther_data (u w : V) (h : u ≠ w) (T : Finset V)
    (hu : u ∈ T) (hw : w ∈ T) :
    (queryWithOther u w h T hu hw).kept = T ∧
    (((queryWithOther u w h T hu hw).left = u ∧ (queryWithOther u w h T hu hw).right = w) ∨
      ((queryWithOther u w h T hu hw).left = w ∧ (queryWithOther u w h T hu hw).right = u)) := by
  by_cases he : u < w <;> simp [queryWithOther,he,Query.kept,Query.left,Query.right]

def otherEnd (u : V) (q : Query V) : V :=
  if q.left = u then q.right else q.left

theorem otherEnd_spec (u : V) (q : Query V) (h : q.left = u ∨ q.right = u) :
    ((q.left = u ∧ q.right = otherEnd u q) ∨
      (q.left = otherEnd u q ∧ q.right = u)) ∧
      u ≠ otherEnd u q ∧ otherEnd u q ∈ q.kept := by
  rcases h with hl | hr
  · have he : otherEnd u q = q.right := by simp [otherEnd,hl]
    refine ⟨Or.inl ⟨hl,he.symm⟩,?_,he.symm ▸ q.right_mem⟩
    intro hz
    exact q.ordered.ne (hl.trans (hz.trans he))
  · have hn : q.left ≠ u := fun he => q.ordered.ne (he.trans hr.symm)
    have he : otherEnd u q = q.left := by simp [otherEnd,hn]
    refine ⟨Or.inr ⟨he.symm,hr⟩,?_,he.symm ▸ q.left_mem⟩
    exact fun hz => hn (hz.trans he).symm

theorem query_eq_of_pair {p q : Query V} {u w : V}
    (hp : (p.left = u ∧ p.right = w) ∨ (p.left = w ∧ p.right = u))
    (hq : (q.left = u ∧ q.right = w) ∨ (q.left = w ∧ q.right = u))
    (ht : p.kept = q.kept) : p = q := by
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact Query.ext_data (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm) ht
  · have ha : u < w := by simpa only [hp.1,hp.2] using p.ordered
    have hb : w < u := by simpa only [hq.1,hq.2] using q.ordered
    exact False.elim (lt_asymm ha hb)
  · have ha : w < u := by simpa only [hp.1,hp.2] using p.ordered
    have hb : u < w := by simpa only [hq.1,hq.2] using q.ordered
    exact False.elim (lt_asymm ha hb)
  · exact Query.ext_data (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm) ht

theorem queryWithOther_other (u w : V) (h : u ≠ w) (T : Finset V)
    (hu : u ∈ T) (hw : w ∈ T) :
    otherEnd u (queryWithOther u w h T hu hw) = w := by
  rcases (queryWithOther_data u w h T hu hw).2 with hs | hs
  · simp [otherEnd,hs.1,hs.2]
  · simp [otherEnd,hs.1,hs.2,h.symm]

theorem chosen_other_ne (N : Finset V) (u v : V) (hu : u ∉ N) (huv : u ≠ v)
    (p : ↥(choiceSet N v)) : u ≠ p.val.2 := by
  intro he
  have hp := (mem_choiceSet N v p.val).mp p.property
  rcases Finset.mem_insert.mp hp.2 with hv | hm
  · exact huv (he.trans hv)
  · exact hu (he.symm ▸ hp.1 hm)

def chosenQuery (N : Finset V) (u v : V) (hu : u ∉ N) (huv : u ≠ v)
    (p : ↥(choiceSet N v)) : Query V :=
  queryWithOther u p.val.2 (chosen_other_ne N u v hu huv p)
    (insert u (insert v p.val.1)) (Finset.mem_insert_self _ _)
    (Finset.mem_insert.mpr (Or.inr ((mem_choiceSet N v p.val).mp p.property).2))

theorem chosenQuery_kept (N : Finset V) (u v : V) (hu : u ∉ N) (huv : u ≠ v)
    (p : ↥(choiceSet N v)) :
    (chosenQuery N u v hu huv p).kept = insert u (insert v p.val.1) := by
  unfold chosenQuery
  exact (queryWithOther_data _ _ _ _ _ _).1

theorem chosenQuery_pair (N : Finset V) (u v : V) (hu : u ∉ N) (huv : u ≠ v)
    (p : ↥(choiceSet N v)) :
    ((chosenQuery N u v hu huv p).left = u ∧ (chosenQuery N u v hu huv p).right = p.val.2) ∨
    ((chosenQuery N u v hu huv p).left = p.val.2 ∧ (chosenQuery N u v hu huv p).right = u) := by
  unfold chosenQuery
  exact (queryWithOther_data _ _ _ _ _ _).2

theorem chosenQuery_other (N : Finset V) (u v : V) (hu : u ∉ N) (huv : u ≠ v)
    (p : ↥(choiceSet N v)) : otherEnd u (chosenQuery N u v hu huv p) = p.val.2 := by
  unfold chosenQuery
  exact queryWithOther_other _ _ _ _ _ _

theorem chosenQuery_injective (N : Finset V) (u v : V)
    (hu : u ∉ N) (hv : v ∉ N) (huv : u ≠ v) :
    Function.Injective (chosenQuery N u v hu huv) := by
  intro p q he
  have hp := (mem_choiceSet N v p.val).mp p.property
  have hq := (mem_choiceSet N v q.val).mp q.property
  have hup : u ∉ insert v p.val.1 := by
    intro hm
    exact (Finset.mem_insert.mp hm).elim huv (fun h => hu (hp.1 h))
  have huq : u ∉ insert v q.val.1 := by
    intro hm
    exact (Finset.mem_insert.mp hm).elim huv (fun h => hu (hq.1 h))
  have hvp : v ∉ p.val.1 := fun h => hv (hp.1 h)
  have hvq : v ∉ q.val.1 := fun h => hv (hq.1 h)
  have ht : insert u (insert v p.val.1) = insert u (insert v q.val.1) :=
    (chosenQuery_kept N u v hu huv p).symm.trans
      ((congrArg Query.kept he).trans (chosenQuery_kept N u v hu huv q))
  have hR : p.val.1 = q.val.1 := (Finset.insert_right_inj hvp hvq).mp
    ((Finset.insert_right_inj hup huq).mp ht)
  have hw : p.val.2 = q.val.2 :=
    (chosenQuery_other N u v hu huv p).symm.trans
      ((congrArg (otherEnd u) he).trans (chosenQuery_other N u v hu huv q))
  exact Subtype.ext (Prod.ext hR hw)

end Q810
