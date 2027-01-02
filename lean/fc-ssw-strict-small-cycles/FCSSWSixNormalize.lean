/- Exact normalization coverage from eight disjoint 64-mask native shards. -/
import FCSSWSixNormGroup0
import FCSSWSixNormGroup1
namespace FCSSWSix

def witness (m : Fin 512) : Nat :=
  match m.val/64 with
  | 0 => norm0.getD (m.val%64) 0
  | 1 => norm1.getD (m.val%64) 0
  | 2 => norm2.getD (m.val%64) 0
  | 3 => norm3.getD (m.val%64) 0
  | 4 => norm4.getD (m.val%64) 0
  | 5 => norm5.getD (m.val%64) 0
  | 6 => norm6.getD (m.val%64) 0
  | 7 => norm7.getD (m.val%64) 0
  | _ => 0

theorem witness_checked (m : Fin 512) : normOK m.val (witness m)=true := by
  let i : Fin 64 := ⟨m.val%64,Nat.mod_lt _ (by decide)⟩
  have he := Nat.mod_add_div m.val 64
  have hm := m.isLt
  have hb : m.val/64=0 ∨ m.val/64=1 ∨ m.val/64=2 ∨ m.val/64=3 ∨
      m.val/64=4 ∨ m.val/64=5 ∨ m.val/64=6 ∨ m.val/64=7 := by omega
  rcases hb with h|h|h|h|h|h|h|h
  · have hx : m.val%64+0=m.val := by rw [h] at he; omega
    have hk := norm0_checked i
    change normOK (m.val%64+0) (norm0.getD (m.val%64) 0)=true at hk
    rw [hx] at hk
    simpa only [witness,h] using hk
  · have hx : m.val%64+64=m.val := by rw [h] at he; omega
    have hk := norm1_checked i
    change normOK (m.val%64+64) (norm1.getD (m.val%64) 0)=true at hk
    rw [hx] at hk
    simpa only [witness,h] using hk
  · have hx : m.val%64+128=m.val := by rw [h] at he; omega
    have hk := norm2_checked i
    change normOK (m.val%64+128) (norm2.getD (m.val%64) 0)=true at hk
    rw [hx] at hk
    simpa only [witness,h] using hk
  · have hx : m.val%64+192=m.val := by rw [h] at he; omega
    have hk := norm3_checked i
    change normOK (m.val%64+192) (norm3.getD (m.val%64) 0)=true at hk
    rw [hx] at hk
    simpa only [witness,h] using hk
  · have hx : m.val%64+256=m.val := by rw [h] at he; omega
    have hk := norm4_checked i
    change normOK (m.val%64+256) (norm4.getD (m.val%64) 0)=true at hk
    rw [hx] at hk
    simpa only [witness,h] using hk
  · have hx : m.val%64+320=m.val := by rw [h] at he; omega
    have hk := norm5_checked i
    change normOK (m.val%64+320) (norm5.getD (m.val%64) 0)=true at hk
    rw [hx] at hk
    simpa only [witness,h] using hk
  · have hx : m.val%64+384=m.val := by rw [h] at he; omega
    have hk := norm6_checked i
    change normOK (m.val%64+384) (norm6.getD (m.val%64) 0)=true at hk
    rw [hx] at hk
    simpa only [witness,h] using hk
  · have hx : m.val%64+448=m.val := by rw [h] at he; omega
    have hk := norm7_checked i
    change normOK (m.val%64+448) (norm7.getD (m.val%64) 0)=true at hk
    rw [hx] at hk
    simpa only [witness,h] using hk

theorem normalizes (m : Fin 512) :
    ∃ k : Nat, ∃ r : Pt, ∃ rev : Bool, k∈reps ∧
      ∀ e : Ix, let p := liftPair r rev (edge k e)
        edge m.val (pairIndex p.1 p.2)=p := by
  have h := normOK_sound (witness_checked m)
  exact ⟨repOf (witness m),rotOf (witness m),revOf (witness m),h.1,h.2⟩

end FCSSWSix
