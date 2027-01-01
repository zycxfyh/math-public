import PendantNativeGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace PendantExtension

variable {V A : Type*}

def oldHom (G : SimpleGraph V) (attach : A ↪ V) (t : Nat) :
    G →g nativeGraph G attach t := ⟨Sum.inl,fun h => h⟩

theorem old_reachable (G : SimpleGraph V) (attach : A ↪ V) (t : Nat)
    (u v : V) (h : G.Reachable u v) :
    (nativeGraph G attach t).Reachable (Sum.inl u) (Sum.inl v) :=
  SimpleGraph.Reachable.map (oldHom G attach t) h

theorem arm_reachable (G : SimpleGraph V) (attach : A ↪ V) (t : Nat) (a : A) :
    ∀ n : Nat, ∀ h : n<t,
      (nativeGraph G attach t).Reachable (Sum.inl (attach a)) (Sum.inr (a,⟨n,h⟩)) := by
  intro n
  induction n with
  | zero =>
    intro h
    have he : (nativeGraph G attach t).Adj (Sum.inl (attach a))
        (Sum.inr (a,⟨0,h⟩)) := ⟨rfl,rfl⟩
    exact he.reachable
  | succ n ih =>
    intro h
    have hn : n<t := by omega
    have he : (nativeGraph G attach t).Adj (Sum.inr (a,⟨n,hn⟩))
        (Sum.inr (a,⟨n+1,h⟩)) := ⟨rfl,Or.inl rfl⟩
    exact (ih hn).trans he.reachable

/-- Finite or infinite old graph, any number of selected attachments:
    the native pendant expansion is connected whenever the old graph
    is connected. Zero-length arms add no new tags. -/
theorem native_connected (G : SimpleGraph V) (attach : A ↪ V) (t : Nat)
    (hG : G.Connected) : (nativeGraph G attach t).Connected := by
  obtain ⟨r,hr⟩ := G.connected_iff_exists_forall_reachable.mp hG
  refine (nativeGraph G attach t).connected_iff_exists_forall_reachable.mpr
    ⟨Sum.inl r,?_⟩
  intro x
  cases x with
  | inl v => exact old_reachable G attach t r v (hr v)
  | inr w =>
    obtain ⟨a,i⟩ := w
    exact (old_reachable G attach t r (attach a) (hr (attach a))).trans
      (arm_reachable G attach t a i.val i.isLt)

end PendantExtension
