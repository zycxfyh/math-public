/-
SPDX-License-Identifier: Apache-2.0
The branch-to-leaf transfer. Two applications of the upstream regraft lemma
keep the vertices fixed, preserve all other degrees and delete one element
of the set of degree-three vertices without neighbours outside the tree.
-/
import MathResearch.Stuck

namespace LocalTransfer
open Finset OreTree OreTree.Tr
open OreTree.Mx (C0)

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S U : Finset V} {d : V → ℕ} {p : V → V} {a c : V}

/-- Actual rooted tree, same vertex set, and the two simultaneous degree changes. -/
theorem transfer (h : Adm G S U d) (r : RT G p U a)
    (hd : ∀ v ∈ U, dg p U a v = d v)
    (da : d a = 1) (live : dR G U a ≠ 0) (hc : c ∈ C0 G U d)
    (all : ∀ v ∈ kids p U a c, G.Adj a v) :
    ∃ e, Adm G S U e ∧ e a = 3 ∧ e c = 1 ∧ (∀ w, w ≠ a → w ≠ c → e w = d w) ∧
      C0 G U e = (C0 G U d).erase c := by
  obtain ⟨cu, dc, _⟩ := mem_filter.mp hc
  have ha := r.root_mem
  have ca : c ≠ a := by intro hca; rw [hca] at dc; omega
  have aS : a ∈ S := by by_contra h'; have := h.even a ha h'; omega
  have cS : c ∈ S := by by_contra h'; have := h.even c cu h'; omega
  have count : #(kids p U a c) = 2 := by
    have e := hd c cu
    simp [dg,ca] at e
    omega
  obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp count
  have hu : u ∈ kids p U a c := by simp [eq]
  have hv : v ∈ kids p U a c := by simp [eq]
  obtain ⟨uU,ua,pu⟩ := mem_kids.mp hu
  obtain ⟨vU,va,pv⟩ := mem_kids.mp hv
  obtain ⟨ru,du⟩ := r.regraft uU ua ha
    (fun k => by rw [r.iterate_root]; exact ua.symm) (all u hu).symm
  obtain ⟨rv,dv⟩ := ru.regraft vU va ha
    (fun k => by rw [ru.iterate_root]; exact va.symm) (all v hv).symm
  let e (x : V) : ℕ := if x = a then 3 else if x = c then 1 else d x
  have tr : Tr G U e := by
    refine ⟨_, a, rv, fun x hx => ?_⟩
    have u1 := du x
    have v1 := dv x
    rw [pu,hd x hx] at u1
    rw [Function.update_of_ne uv.symm, pv] at v1
    dsimp [e]
    by_cases ax : x = a
    · subst x; simp [ca.symm, da] at u1 v1 ⊢; omega
    by_cases cx : x = c
    · subst x; simp [ca, dc] at u1 v1 ⊢; omega
    simp [ax,cx] at u1 v1 ⊢
    omega
  have changed : ∀ w, w ≠ a → w ≠ c → e w = d w := by
    intro w wa wc; simp [e, wa, wc]
  refine ⟨e, ⟨tr,h.cover,?_,?_,h.two⟩,by simp [e],by simp [e,ca],changed,?_⟩
  · intro w hw hwS
    by_cases wa : w = a
    · subst w; simp [e]
    by_cases wc : w = c
    · subst w; simp [e,ca]
    rw [changed w wa wc]
    exact h.odd w hw hwS
  · intro w hw hwS
    rw [changed w (fun hh => hwS (hh ▸ aS)) (fun hh => hwS (hh ▸ cS))]
    exact h.even w hw hwS
  · ext w
    by_cases wa : w = a
    · subst w; simp [C0,live]
    by_cases wc : w = c
    · subst w; simp [C0,e,ca]
    simp [C0,wc,changed w wa wc]

/-- Only the selected live leaf a and the inactive branch c change degree. -/
def Swing (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (d e : V → ℕ) : Prop :=
  ∃ a ∈ U, ∃ c ∈ C0 G U d, d a = 1 ∧ dR G U a ≠ 0 ∧ e a = 3 ∧ e c = 1 ∧
    (∀ w, w ≠ a → w ≠ c → e w = d w)

/-- If no improving swing exists, each inactive branch has a child missing the root. -/
theorem missing_child (h : Adm G S U d)
    (minimal : ∀ e, Adm G S U e → Swing G U d e → #(C0 G U d) ≤ #(C0 G U e))
    (r : RT G p U a) (hd : ∀ v ∈ U, dg p U a v = d v)
    (da : d a = 1) (live : dR G U a ≠ 0) (hc : c ∈ C0 G U d) :
    ∃ v ∈ kids p U a c, ¬ G.Adj a v := by
  by_contra! h'
  obtain ⟨e,he,ea,ec,rest,eq⟩ := transfer h r hd da live hc h'
  have hh := minimal e he ⟨a, r.root_mem, c, hc, da, live, ea, ec, rest⟩
  rw [eq] at hh
  have := card_erase_add_one hc
  omega

end LocalTransfer
