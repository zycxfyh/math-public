import OPL144NativeSpaces

open OPL144

#print axioms polyCode_coeff
#print axioms polyCode_xor
#print axioms polyCode_inj
#print axioms polyCode_encode
#print axioms monic_has_code
#print axioms qCode_inj
#print axioms qCode_shiftReduce
#print axioms qCode_mulCode
#print axioms remBits_sound
#print axioms irreducible_from_check
#print axioms irreducible11
#print axioms irreducible13
#print axioms nativeField11
#print axioms nativeField13
#print axioms native_finrank11
#print axioms native_finrank13
#print axioms native11_product_inj
#print axioms native13_product_inj
#print axioms native11_product_ne_zero
#print axioms native13_product_ne_zero
#print axioms codedSpace_finrank
#print axioms codedSpaces_product_inj
#print axioms native11_spaces
#print axioms native13_spaces

example : qCode 11 2053 1 * qCode 11 2053 2 =
    qCode 11 2053 2 * qCode 11 2053 1 := mul_comm _ _

example : qCode 11 2053 1 * qCode 11 2053 1 ≠ 0 :=
  native11_product_ne_zero (by decide) (by decide)
