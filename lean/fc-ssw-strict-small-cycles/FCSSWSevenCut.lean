/- Checked per-colour cuts inside an actual proper seven-cycle interval.
   A crossing candidate may be rejected only by the sound actual-arc test.
   We do not need correctness or completeness of a BFS used to find cuts. -/
import FCSSWSevenArc

namespace FCSSWSevenCert
open FCSSWStrictCycle FCSSWSeven
variable {G : Digraph P7} {c : P7→P7→Hue}

abbrev Cuts := Vector Nat 3

def cutMember (cuts : Cuts) (k : Hue) (i : P7) : Bool :=
  (cuts[k.val]'k.isLt).testBit i.val

def intervalCutOK (s : State) (r : P7) {d : Nat} (hd : d≤5) (cuts : Cuts) : Bool :=
  decide (∀ k : Hue,
    cutMember cuts k (intervalIndex r hd 0)=true ∧
    cutMember cuts k (intervalIndex r hd (Fin.last d))=false ∧
    ∀ a b : Fin (d+1),
      cutMember cuts k (intervalIndex r hd a)=true →
      cutMember cuts k (intervalIndex r hd b)=false →
      mayArc s (intervalIndex r hd a) (intervalIndex r hd b) k=false)

theorem interval_cut_contradiction (hT : TournamentLiteral G)
    (hNR : ¬ HasRainbowTriangle G c) (hs : ∀ i, StrictArc G c i (i+1))
    {s : State} (hv : Valid G c s) (r : P7) {d : Nat} (hd : d≤5) (cuts : Cuts)
    (hcut : intervalCutOK s r hd cuts=true) : False := by
  have hcond : ∀ k : Hue,
    cutMember cuts k (intervalIndex r hd 0)=true ∧
    cutMember cuts k (intervalIndex r hd (Fin.last d))=false ∧
    ∀ a b : Fin (d+1),
      cutMember cuts k (intervalIndex r hd a)=true →
      cutMember cuts k (intervalIndex r hd b)=false →
      mayArc s (intervalIndex r hd a) (intervalIndex r hd b) k=false := by
    simpa only [intervalCutOK,decide_eq_true_eq] using hcut
  obtain ⟨k,hk⟩ := interval_source hT hNR (id:P7→P7) Function.injective_id
    hs r hd (Fin.last d)
  let v := intervalIndex r hd
  change Relation.ReflTransGen (fun a b : Fin (d+1) =>
    G.Adj (v a) (v b) ∧ c (v a) (v b)=k) 0 (Fin.last d) at hk
  have aux : ∀ j, Relation.ReflTransGen (fun a b : Fin (d+1) =>
      G.Adj (v a) (v b) ∧ c (v a) (v b)=k) 0 j →
      cutMember cuts k (v j)=true := by
    intro j hj
    induction hj with
    | refl => exact (hcond k).1
    | @tail a b _ he ih =>
      cases hval : cutMember cuts k (v b) with
      | true => rfl
      | false =>
        have hbad := (hcond k).2.2 a b ih hval
        have hgood := may_arc_actual hT hNR hs hv he.1 he.2
        exact False.elim (Bool.noConfusion (hbad.symm.trans hgood))
  exact Bool.noConfusion ((hcond k).2.1.symm.trans (aux _ hk))

end FCSSWSevenCert
