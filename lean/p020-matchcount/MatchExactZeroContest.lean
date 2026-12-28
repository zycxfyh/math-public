import MatchExactZeroPrefix
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate

-- Executable weighted adversary data; numeric weights are sufficient (no
-- materialized forest component sets). `firstParent` records the first-loss
-- edge. `extraLoser` explicitly counts repeated/self comparison events.
structure Contest (m : Nat) where
  ranks : Order m
  roots : Finset (Key m)
  weight : Key m → Nat
  firstParent : Key m → Option (Key m)
  extraLoser : List (Option (Key m))
  edges : State m
  comparisons : Nat

def initial (m : Nat) : Contest m :=
  ⟨id,Finset.univ,fun _=>1,fun _=>none,[],[],0⟩

def directChildren {m : Nat} (s : Contest m) (r : Key m) : Finset (Key m) :=
  Finset.univ.filter fun x => s.firstParent x=some r

def dirty {m : Nat} (s : Contest m) : Finset (Key m) := (s.extraLoser.filterMap id).toFinset

def cleanChildren {m : Nat} (s : Contest m) (r : Key m) : Finset (Key m) :=
  (directChildren s r \ dirty s).filter fun x => pairOf r≠pairOf x

-- The invariants are declared explicitly, rather than treated as axioms.
-- They still need preservation proofs for the executable step below.
def Valid {m : Nat} (s : Contest m) : Prop :=
  Function.Injective s.ranks ∧ Respects s.ranks s.edges ∧
  (∀ r, r∈s.roots ↔ s.firstParent r=none) ∧
  (∀ r∈s.roots, Undefeated s.edges r) ∧
  (∀ r∈s.roots, 0<s.weight r ∧ s.weight r≤2^(directChildren s r).card) ∧
  (∑ r∈s.roots,s.weight r)=2*m ∧
  s.comparisons = 2*m-s.roots.card+s.extraLoser.length ∧
  (∀ e∈s.edges, s.firstParent e.2=some e.1 ∨ some e.2∈s.extraLoser)

def chooseWinner {m : Nat} (s : Contest m) (a b : Key m) : Bool :=
  if a∈s.roots then
    if b∈s.roots then decide (s.weight b≤s.weight a) else true
  else if b∈s.roots then false else decide (s.ranks a<s.ranks b)

def step {m : Nat} (s : Contest m) (a b : Key m) : Bool × Contest m :=
  if a=b then (false,{s with extraLoser:=none::s.extraLoser,comparisons:=s.comparisons+1}) else
  let yes:=chooseWinner s a b
  let w:=if yes then a else b
  let l:=if yes then b else a
  let p:=if w∈s.roots then promote s.ranks w 0 (by omega) else s.ranks
  let s' : Contest m := {s with ranks:=p,edges:=(w,l)::s.edges,comparisons:=s.comparisons+1}
  if w∈s.roots ∧ l∈s.roots then
    (yes,{s' with roots:=s.roots.erase l,weight:=Function.update s.weight w (s.weight w+s.weight l),firstParent:=Function.update s.firstParent l (some w)})
  else (yes,{s' with extraLoser:=some l::s.extraLoser})

-- Local facts used by preservation and the final clean-child accounting.
theorem clean_only_pred {m : Nat} {s : Contest m} (hs : Valid s) (r x : Key m)
    (hx : x∈cleanChildren s r) : OnlyPred s.edges r x := by
  have hx' := (Finset.mem_filter.mp hx).1
  have hxparent := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx').1).2
  have hdirty := (Finset.mem_sdiff.mp hx').2
  intro e he hxe
  have hcases := hs.2.2.2.2.2.2.2 e he
  rw [hxe] at hcases
  rcases hcases with h|h
  · exact Option.some.inj (h.symm.trans hxparent)
  · exact False.elim (hdirty (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨some x,h,rfl⟩)))

-- Remaining proof work: init/step maintain Valid; step preserves all
-- old comparisons and records the branch condition; direct-child counting
-- after first defeat; root classification; demonstrate every short valid
-- Contest supplies PrefixCertificate; tree traversal/feasible completion.
-- No theorem claiming these obligations have been established in this file.
#print axioms clean_only_pred
end MatchingCount.RankTwo.AnnZero.ExactCandidate
