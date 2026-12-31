/- Fixed finite blockers, each at most four genuinely free rows.
   Domain values are computed by IARQDM22Core, not asserted from hosted search. -/
import IARQDM22Seed

set_option autoImplicit false
namespace IARQDM22

def witnessRows (x : Row) : List Row :=
  match x.val with
  | 6 => [15,16,7,8]
  | 7 => [16,17,6,8]
  | 8 => [15,17,6,7]
  | 9 => [13,14,6,16]
  | 10 => [12,14,6,9]
  | 11 => [12,13,7,10]
  | 12 => [20,10,22]
  | 13 => [20,9,22]
  | 14 => [20,9,22]
  | 15 => [19,6,21]
  | 16 => [19,6,21]
  | 17 => [19,7,21]
  | 18 => [12,13,14,21]
  | 19 => [15,16,18]
  | 20 => [12,13,18]
  | 21 => [15,16,17]
  | 22 => [12,13,14]
  | _ => []

def GoodBlock (x : Row) : Prop :=
  (∀ r : Row, r ∈ witnessRows x → RowValid x r) ∧
  (witnessRows x).Nodup ∧ survivors seed x (witnessRows x) = []

instance (x : Row) : Decidable (GoodBlock x) := by unfold GoodBlock; infer_instance

end IARQDM22
