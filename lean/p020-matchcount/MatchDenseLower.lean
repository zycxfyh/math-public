import MatchDenseSensitivity
namespace MatchingCount.DenseAnnouncement
open MemoTree GeneralCharge

def bitOracle {q:Nat} (f:Nat→Bool) (c:Constraint (2*q)) : Bool :=
  decide (bitOrder f c.1<bitOrder f c.2)

theorem run_leaf_agree {Q R:Type*} (a b:Q→Bool) (t:MemoTree.Tree Q R)
    (h:∀ c∈(run a t).2,a c=b c) : (run b t).1=(run a t).1 := by
  induction t with
  | leaf x => rfl
  | query c y n iy inn =>
    cases ha:a c with
    | false =>
      have hb:b c=false:=((h c (by simp [run,ha])).symm.trans ha)
      simp only [run,ha,hb,if_false,Prod.fst]
      exact inn (fun d hd=>h d (by simp [run,ha,hd]))
    | true =>
      have hb:b c=true:=((h c (by simp [run,ha])).symm.trans ha)
      simp only [run,ha,hb,if_true,Prod.fst]
      exact iy (fun d hd=>h d (by simp [run,ha,hd]))

theorem sensitive_path_lower {q:Nat} {R:Type*} (t:MemoTree.Tree (Constraint (2*q)) R)
    (hneq:∀ i:Fin q,(run (bitOracle noBits) t).1≠(run (bitOracle (oneBit i.val)) t).1) :
    q≤(run (bitOracle noBits) t).2.length := by
  classical
  let T:=(run (bitOracle noBits) t).2
  let xs:=T.map sensitiveCode
  have hcover:∀ i:Fin q,some i∈xs:=by
    intro i
    by_contra hn
    apply hneq i
    symm
    apply run_leaf_agree
    intro c hc
    have hnS:¬sensitive i c:=by
      intro hh
      exact hn (List.mem_map.mpr ⟨c,hc,sensitiveCode_eq c i hh⟩)
    have H:(bitOrder noBits c.1<bitOrder noBits c.2) ↔
       (bitOrder (oneBit i.val) c.1<bitOrder (oneBit i.val) c.2):=by
      simpa [sensitive] using hnS
    unfold bitOracle
    by_cases hh:bitOrder noBits c.1<bitOrder noBits c.2
    · simp [hh,H.mp hh]
    · have hn:¬bitOrder (oneBit i.val) c.1<bitOrder (oneBit i.val) c.2:=fun he=>hh (H.mpr he)
      simp [hh,hn]
  have hsub:(Finset.univ : Finset (Fin q))⊆DistinctCharge.keys xs:=by
    intro i _
    exact keys_mem_of_list_mem (hcover i)
  have H:=Finset.card_le_card hsub
  simp only [Finset.card_univ,Fintype.card_fin] at H
  have hb:=DistinctCharge.partition_budget (fun _ : Fin q=>false) xs
  rw [←DistinctCharge.keys_eq_kept] at hb
  have hh:xs.length=T.length:=by simp [xs]
  change q≤T.length
  omega

def orderOracle {m:Nat} (p:Order m) (c:Constraint m) : Bool :=
  decide (p c.1<p c.2)

theorem announcement_count_lower {q:Nat} (hq:0<q)
    (t:MemoTree.Tree (Constraint (2*q)) Nat)
    (hc:∀ p:Order (2*q),Function.Injective p →
      (run (orderOracle p) t).1=pairCount p (denseTarget hq)) :
    q≤(run (orderOracle (bitOrder (q:=q) noBits)) t).2.length := by
  apply sensitive_path_lower
  intro i
  have h0:=hc (bitOrder noBits) (bitOrder_inj noBits)
  have h1:=hc (bitOrder (oneBit i.val)) (bitOrder_inj (oneBit i.val))
  rw [noBits_count hq] at h0
  rw [oneBit_count hq i] at h1
  change (run (bitOracle noBits) t).1=0 at h0
  change (run (bitOracle (oneBit i.val)) t).1=1 at h1
  rw [h0,h1]
  decide

theorem announcement_zero_test_lower {q:Nat} (hq:0<q)
    (t:MemoTree.Tree (Constraint (2*q)) Bool)
    (hc:∀ p:Order (2*q),Function.Injective p →
      (run (orderOracle p) t).1=decide (pairCount p (denseTarget hq)=0)) :
    q≤(run (orderOracle (bitOrder (q:=q) noBits)) t).2.length := by
  apply sensitive_path_lower
  intro i
  have h0:=hc (bitOrder noBits) (bitOrder_inj noBits)
  have h1:=hc (bitOrder (oneBit i.val)) (bitOrder_inj (oneBit i.val))
  rw [noBits_count hq] at h0
  rw [oneBit_count hq i] at h1
  change (run (bitOracle noBits) t).1=true at h0
  change (run (bitOracle (oneBit i.val)) t).1=false at h1
  rw [h0,h1]
  decide

#print axioms sensitive_path_lower
#print axioms announcement_count_lower
#print axioms announcement_zero_test_lower
end MatchingCount.DenseAnnouncement

