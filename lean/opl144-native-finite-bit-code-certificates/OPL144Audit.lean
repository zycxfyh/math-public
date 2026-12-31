import OPL144Code

open OPL144

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem mod11_irred_check : irreducibleCheck 11 2053 = true := by decide
theorem mod13_irred_check : irreducibleCheck 13 8219 = true := by decide
theorem A_independent_code : (combinations A).Nodup := by decide
theorem B11_independent_code : (combinations B11).Nodup := by decide
theorem B13_independent_code : (combinations B13).Nodup := by decide
theorem all11_products_nonzero :
    (products 11 2053 A B11).all (fun a => a != 0) = true := by decide
theorem all13_products_nonzero :
    (products 13 8219 A B13).all (fun a => a != 0) = true := by decide
theorem all11_products_distinct : (products 11 2053 A B11).Nodup := by decide
theorem all13_products_distinct : (products 13 8219 A B13).Nodup := by decide
theorem count11_products : (products 11 2053 A B11).length = 225 := by decide
theorem count13_products : (products 13 8219 A B13).length = 225 := by decide

#print axioms mod11_irred_check
#print axioms mod13_irred_check
#print axioms A_independent_code
#print axioms B11_independent_code
#print axioms B13_independent_code
#print axioms all11_products_nonzero
#print axioms all13_products_nonzero
#print axioms all11_products_distinct
#print axioms all13_products_distinct
#print axioms count11_products
#print axioms count13_products
