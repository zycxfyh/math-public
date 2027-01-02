import Q810CounterexampleCavityAverage
import Mathlib.Tactic.Positivity

namespace Q810.Counterexample
open Finset
open scoped BigOperators Classical

theorem nil_not_prefixSet (p : List BaseV) : [] ∉ prefixSet p := by
  intro h
  obtain ⟨k,hk,he⟩ := Finset.mem_image.mp h
  have hlen : k+1 ≤ p.length := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  have hh := congrArg List.length he
  simp [List.length_take,Nat.min_eq_left hlen] at hh

theorem prefixSet_cons (z : BaseV) (p : List BaseV) :
    prefixSet (z::p) = insert [z] ((prefixSet p).image (List.cons z)) := by
  ext w
  constructor
  · intro hw
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hw
    cases k with
    | zero => simp
    | succ k =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      refine ⟨p.take (k+1),?_,rfl⟩
      apply Finset.mem_image.mpr
      refine ⟨k,?_,rfl⟩
      have hh := Finset.mem_range.mp hk
      simp only [List.length_cons] at hh
      exact Finset.mem_range.mpr (by omega)
  · intro hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · apply Finset.mem_image.mpr
      exact ⟨0,Finset.mem_range.mpr (by simp),rfl⟩
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hq
      apply Finset.mem_image.mpr
      refine ⟨k+1,?_,rfl⟩
      have hh := Finset.mem_range.mp hk
      exact Finset.mem_range.mpr (by simpa using Nat.succ_lt_succ hh)

theorem prefixSet_cons_diff_same (z : BaseV) (p q : List BaseV) :
    (prefixSet (z::p) \ prefixSet (z::q)).card =
      (prefixSet p \ prefixSet q).card := by
  have he : prefixSet (z::p) \ prefixSet (z::q) =
      (prefixSet p \ prefixSet q).image (List.cons z) := by
    rw [prefixSet_cons,prefixSet_cons]
    ext w
    constructor
    · intro h
      obtain ⟨hp,hq⟩ := Finset.mem_sdiff.mp h
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact False.elim (hq (Finset.mem_insert_self _ _))
      · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
        refine Finset.mem_image.mpr ⟨t,Finset.mem_sdiff.mpr ⟨ht,?_⟩,rfl⟩
        intro hh
        exact hq (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t,hh,rfl⟩))
    · intro h
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hp,hq⟩ := Finset.mem_sdiff.mp ht
      refine Finset.mem_sdiff.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t,hp,rfl⟩),?_⟩
      intro hh
      rcases Finset.mem_insert.mp hh with he | hh
      · exact nil_not_prefixSet p ((List.cons.inj he).2 ▸ hp)
      · obtain ⟨t',ht',he⟩ := Finset.mem_image.mp hh
        exact hq ((List.cons.inj he).2 ▸ ht')
  rw [he,Finset.card_image_of_injOn]
  intro x hx y hy he
  exact (List.cons.inj he).2

theorem prefixSet_cons_head {z : BaseV} {p w : List BaseV}
    (h : w ∈ prefixSet (z::p)) : ∃ t, w = z::t := by
  rw [prefixSet_cons] at h
  rcases Finset.mem_insert.mp h with rfl | h
  · exact ⟨[],rfl⟩
  · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    exact ⟨t,rfl⟩

theorem prefixSet_cons_diff_other {z w : BaseV} (hne : z ≠ w) (p q : List BaseV) :
    (prefixSet (z::p) \ prefixSet (w::q)).card = (z::p).length := by
  have hd : Disjoint (prefixSet (z::p)) (prefixSet (w::q)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu⟩ := prefixSet_cons_head hx
    obtain ⟨v,hv⟩ := prefixSet_cons_head hy
    exact hne (List.cons.inj (hu.symm.trans hv)).1
  have he : prefixSet (z::p) \ prefixSet (w::q) = prefixSet (z::p) := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_sdiff.mp hx).1
    · intro hx
      exact Finset.mem_sdiff.mpr ⟨hx,fun hy => (Finset.disjoint_left.mp hd) hx hy⟩
  rw [he,prefix_card]

theorem conditionalMass_nil (a : Arc) (h : ℕ) :
    conditionalMass h a [] = pathMass h a := by
  have he : prefixSet ([] : List BaseV) = ∅ := by simp [prefixSet]
  simp only [conditionalMass,pathMass,he,Finset.sdiff_empty,prefix_card]

theorem conditionalMass_le (a : Arc) (h : ℕ) {q : List BaseV}
    (hq : q ∈ nodes h a) : conditionalMass h a q ≤ 52 * ((q.length : ℚ)+1) := by
  induction h generalizing a q with
  | zero =>
    have he : q = [] := Finset.mem_singleton.mp hq
    subst q
    rw [conditionalMass_nil,pathMass_zero]
    norm_num
  | succ h ih =>
    cases q with
    | nil =>
      rw [conditionalMass_nil]
      have hh := (pathMass_le a (h+1)).trans (A_bounds a).2
      simpa using hh.trans (by norm_num : (51:ℚ) ≤ 52)
    | cons z q =>
      rcases (mem_nodes_succ a h (z::q)).mp hq with hn | ⟨b,hb,t,ht,he⟩
      · cases hn
      have hez : z = b.val.1 := (List.cons.inj he).1
      have het : q = t := (List.cons.inj he).2
      subst z
      subst t
      let f (c : Arc) : ℚ :=
        ∑ p ∈ nodes h c, (1/2 : ℚ)^((prefixSet (c.val.1::p) \ prefixSet (b.val.1::q)).card)
      have hbvalue : f b = conditionalMass h b q := by
        simp only [f,conditionalMass,prefixSet_cons_diff_same]
      have hothers : ∀ c ∈ (children a).erase b, f c ≤ 26 := by
        intro c hc
        have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
        have hc' : c ∈ children a := (Finset.mem_erase.mp hc).2
        have hne : c.val.1 ≠ b.val.1 :=
          fun hh => hcb (child_first_injective a hc' hb hh)
        have hv : f c = (1/2 : ℚ)*pathMass h c := by
          unfold f pathMass
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          rw [prefixSet_cons_diff_other hne]
          simp [pow_succ,mul_comm]
        rw [hv]
        have hm := (pathMass_le c h).trans (A_bounds c).2
        linarith
      have hcard : ((children a).erase b).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hb]
        have hh := child_card_le_two a
        omega
      have hsum : (∑ c ∈ (children a).erase b, f c) ≤ 26 := by
        calc
          _ ≤ ∑ c ∈ (children a).erase b, (26:ℚ) := Finset.sum_le_sum hothers
          _ = (((children a).erase b).card : ℚ)*26 := by simp [nsmul_eq_mul]
          _ ≤ 26 := by
            have hh : (((children a).erase b).card : ℚ) ≤ 1 := by exact_mod_cast hcard
            linarith
      have hchosen := ih b ht
      unfold conditionalMass
      rw [nodes_sum_succ]
      change (1/2 : ℚ)^((prefixSet [] \ prefixSet (b.val.1::q)).card) +
        (∑ c ∈ children a, f c) ≤ _
      have hn : prefixSet ([] : List BaseV) = ∅ := by simp [prefixSet]
      rw [hn,Finset.empty_sdiff,Finset.card_empty,pow_zero,← Finset.sum_erase_add _ _ hb,hbvalue]
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith

noncomputable def goodMassAt (h : ℕ) (a : Arc) : ℚ := by
  classical
  exact avg ((nodes h a).erase []) (fun S =>
    if avoidsFrontier h a S then ((cluster h a S).card : ℚ) else 0)

theorem avg_bad_le (a : Arc) (h : ℕ) :
    avg ((nodes h a).erase []) (fun S =>
      if avoidsFrontier h a S then 0 else ((cluster h a S).card : ℚ)) ≤
        52*((h:ℚ)+1)*frontierMass h a := by
  classical
  let F := (nodes h a).filter (fun p => p.length = h)
  have hpoint (S : Finset (List BaseV)) :
      (if avoidsFrontier h a S then 0 else ((cluster h a S).card : ℚ)) ≤
        ∑ q ∈ F, if q ∈ cluster h a S then ((cluster h a S).card : ℚ) else 0 := by
    by_cases hs : avoidsFrontier h a S
    · rw [if_pos hs]
      exact Finset.sum_nonneg fun q _ => by positivity
    · rw [if_neg hs]
      unfold avoidsFrontier at hs
      push_neg at hs
      obtain ⟨q,hq,hql⟩ := hs
      have hqn := (Finset.mem_filter.mp hq).1
      have hlen : q.length = h := le_antisymm (nodes_length_le hqn) hql
      have hF : q ∈ F := Finset.mem_filter.mpr ⟨hqn,hlen⟩
      have hi := Finset.single_le_sum
        (f := fun p => if p ∈ cluster h a S then ((cluster h a S).card : ℚ) else 0)
        (fun p (_ : p ∈ F) => by positivity) hF
      rwa [if_pos hq] at hi
  calc
    _ ≤ avg ((nodes h a).erase []) (fun S =>
        ∑ q ∈ F, if q ∈ cluster h a S then ((cluster h a S).card : ℚ) else 0) :=
      cavity_avg_le _ _ _ (fun S _ => hpoint S)
    _ = ∑ q ∈ F, avg ((nodes h a).erase []) (fun S =>
        if q ∈ cluster h a S then ((cluster h a S).card : ℚ) else 0) := cavity_avg_sum _ _ _
    _ ≤ ∑ q ∈ F, (52*((h:ℚ)+1))*(1/2:ℚ)^q.length := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hqn,hl⟩ := Finset.mem_filter.mp hq
      rw [avg_cluster_on_path a h hqn,mul_comm (52*((h:ℚ)+1))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [hl] using conditionalMass_le a h hqn
    _ = _ := by rw [frontierMass,Finset.mul_sum]

theorem good_bad_sum (a : Arc) (h : ℕ) :
    goodMassAt h a + avg ((nodes h a).erase []) (fun S =>
      if avoidsFrontier h a S then 0 else ((cluster h a S).card : ℚ)) = pathMass h a := by
  classical
  unfold goodMassAt
  rw [← cavity_avg_add]
  have he : (fun S => (if avoidsFrontier h a S then ((cluster h a S).card : ℚ) else 0) +
      (if avoidsFrontier h a S then 0 else ((cluster h a S).card : ℚ))) =
        (fun S => ((cluster h a S).card : ℚ)) := by
    funext S
    by_cases hs : avoidsFrontier h a S <;> simp [hs]
  rw [he,avg_cluster]

theorem decay_block : decay^51 < (1/2 : ℚ) := by norm_num [decay]

theorem decay_radius : decay^R < (1/2 : ℚ)^22 := by
  change decay^(51*22) < (1/2 : ℚ)^22
  rw [pow_mul]
  exact pow_lt_pow_left₀ decay_block (pow_nonneg decay_nonneg _) (by decide : (22 : Nat) ≠ 0)

theorem clean_budget :
    (51:ℚ)*decay^(R+1) + 52*((R:ℚ)+1)*51*decay^R < 1 := by
  have hres : decay^(R+1) ≤ decay^R := by
    rw [pow_succ]
    calc
      _ ≤ decay^R * 1 := mul_le_mul_of_nonneg_left (by norm_num [decay])
        (pow_nonneg decay_nonneg _)
      _ = _ := mul_one _
  have hpow : decay^R < (1/4194304 : ℚ) := decay_radius.trans_le (by norm_num)
  have hc : (52:ℚ)*((R:ℚ)+1)*51 = 2978196 := by norm_num [R]
  rw [hc]
  linarith

theorem cleanMass_eq (a : Arc) : cleanMass a = goodMassAt R a := rfl

theorem clean_cavity (a : Arc) : 25 ≤ cleanMass a := by
  rw [cleanMass_eq]
  have hd := (pathMass_deficit a R).2
  have hb := avg_bad_le a R
  have hs := good_bad_sum a R
  have ha := A_bounds a
  have hm : decay^(R+1)*cavityA a ≤ 51*decay^(R+1) := by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left ha.2
      (pow_nonneg decay_nonneg (R+1))
  have hf : frontierMass R a ≤ decay^R*51 :=
    (frontierMass_le a R).trans
      (mul_le_mul_of_nonneg_left ha.2 (pow_nonneg decay_nonneg R))
  have hbad : 52*((R:ℚ)+1)*frontierMass R a ≤
      52*((R:ℚ)+1)*51*decay^R := by
    calc
      _ ≤ 52*((R:ℚ)+1)*(decay^R*51) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      _ = _ := by ring
  linarith [clean_budget,ha.1]

theorem cavity_goal : CavityGoal :=
  ⟨nodes_valid_iff,fun h a => pathMass_le a h,clean_cavity⟩

end Q810.Counterexample
