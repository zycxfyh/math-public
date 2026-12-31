import FCSTParityHubAudit

/-! Independent literal consumer of the parity detour, with a supplied
original path. The direct cycle witness is still an explicit assumption;
this does not extract an attachment T-join from original ST assumptions. -/
namespace IndependentSTHubFresh
open FCSTParity
universe u v w
variable {S : Type u} {T : Type v} {V : Type w}
variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
variable (D : S → S → Prop) (A : T → S → Prop)
variable [DecidableRel D] [∀ t w, Decidable (A t w)]

theorem literal_parity_detour (G : SimpleGraph V) (e : S ⊕ T → V)
    (x y : S) (P : G.Walk (e (.inl y)) (e (.inl x)))
    (Ppath : P.IsPath)
    (p : List (Option T × S)) (hP : P.length = p.length)
    (hlen : 2 ≤ p.length) (hD : ∀ a b, D a b → D b a)
    (hloop : ∀ a, ¬ D a a)
    (hdeg : ∀ v, (Finset.univ.filter (D v)).card ≤ 2)
    (he : ∀ t, (Finset.univ.filter (A t)).card % 2 = 0)
    (ho : ∀ z, z ≠ x → z ≠ y →
      ((Finset.univ.filter (D z)).card +
       (Finset.univ.filter (fun t => A t z)).card) % 2 = 1)
    (hs : (x :: p.map Prod.snd).Nodup)
    (hcov : ∀ a : S, a ∈ x :: p.map Prod.snd)
    (hfirst : p.head? = some (none,y))
    (hl : Legs (attachmentLeg D A) x p)
    (hu : usedHubs p = []) (hc : D (endAt x p) x)
    (hedge : ∀ a b, D a b →
       G.Adj (e (.inl a)) (e (.inl b)) ∨
        (a=x ∧ b=y) ∨ (a=y ∧ b=x))
    (hattach : ∀ t a, A t a → G.Adj (e (.inl a)) (e (.inr t)))
    (hinj : Function.Injective e) :
    ∃ Q : G.Walk (e (.inl y)) (e (.inl x)), Q.IsPath ∧ P.length < Q.length ∧
      (∀ a : S, e (.inl a) ∈ Q.support) ∧ (∃ t : T, e (.inr t) ∈ Q.support) := by
  have hv : ValidState D A x y p := ⟨hs,hcov,hfirst,hl,by rw [hu]; simp⟩
  rw [hP]
  exact parity_native_detour G e D A x y p hlen hD hloop hdeg he ho hv hu hc
    hedge hattach hinj

#print axioms FCSTParity.expand_append
#print axioms FCSTParity.expand_left_mem
#print axioms FCSTParity.expand_right_mem
#print axioms FCSTParity.expand_path_nodup
#print axioms FCSTParity.expand_close_last
#print axioms FCSTParity.legs_without_seam
#print axioms literal_parity_detour
#print axioms FCSTParity.direct_next_unique
#print axioms FCSTParity.direct_tail_unique
#print axioms FCSTParity.hub_free_state_unique
#print axioms FCSTParity.closing_hub_fresh
#print axioms FCSTParity.second_closing_uses_hub
#print axioms FCSTParity.expand_nodup
#print axioms FCSTParity.expand_length
#print axioms FCSTParity.expanded_actual_chain
#print axioms FCSTParity.closing_steps
#print axioms FCSTParity.hub_closure_native_path
#print axioms FCSTParity.parity_native_detour
#print axioms FCSTParity.HubAudit.actual_fixture_detour
#print axioms FCSTParity.HubAudit.expansion_fixture
#print axioms FCSTParity.HubAudit.used_hub_cannot_close
#print axioms FCSTParity.HubAudit.old_valid
#print axioms FCSTParity.HubAudit.old_hub_free
#print axioms FCSTParity.HubAudit.direct_degree
#print axioms FCSTParity.HubAudit.actual_parity
#print axioms FCSTParity.HubAudit.closing_hub_real
end IndependentSTHubFresh
