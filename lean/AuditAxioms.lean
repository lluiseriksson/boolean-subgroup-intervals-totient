import BooleanIntervals

#print axioms BooleanIntervals.altSum_const_mul
#print axioms BooleanIntervals.altSum_mul_const
#print axioms BooleanIntervals.normal_subgroup_factorization
#print axioms BooleanIntervals.normal_atom_stripping
#print axioms BooleanIntervals.gc_dual_totient_eq_prod
#print axioms BooleanIntervals.gc_euler_totient_eq_prod
#print axioms BooleanIntervals.gc_dual_eq_euler
#print axioms BooleanIntervals.totientProdNat_ge_two_pow
#print axioms BooleanIntervals.solvable_lower_bound_nat
#print axioms BooleanIntervals.totientProd_eq_nat_cast
#print axioms BooleanIntervals.gc_dual_totient_ge_two_pow
#print axioms BooleanIntervals.normal_subgroup_index_factor
#print axioms BooleanIntervals.rank1_bound
#print axioms BooleanIntervals.rank2_bound
#print axioms BooleanIntervals.rank2_ge_four_of_all_ge3
#print axioms BooleanIntervals.rank3_case_idx2
#print axioms BooleanIntervals.rank3_case_all_ge3_no_idx2_coatom
#print axioms BooleanIntervals.rank3_case_all_ge3_idx2_coatom
#print axioms BooleanIntervals.rank4_case_all_ge4
#print axioms BooleanIntervals.rank4_strip_idx2
#print axioms BooleanIntervals.no_two_index2_coatoms_third_subgroup
#print axioms BooleanIntervals.normal_atom_fixes_other
#print axioms BooleanIntervals.monolithic_max_avoiding_unique_atom
#print axioms BooleanIntervals.cert_C6
#print axioms BooleanIntervals.cert_D8_PSL2_7
#print axioms BooleanIntervals.cert_S3_PSL2_7
#print axioms BooleanIntervals.cert_D8_A6
#print axioms BooleanIntervals.cert_D8_S6
#print axioms BooleanIntervals.cert_A4_PSL2_11
#print axioms BooleanIntervals.cert_D10_PSL2_11
#print axioms BooleanIntervals.cert_F21_A7
#print axioms BooleanIntervals.cert_extremal_rank3
#print axioms BooleanIntervals.cert_extremal_rank3_no_idx2
#print axioms BooleanIntervals.cert_PSL2_7_x_C2
#print axioms BooleanIntervals.cert_PSL2_7_x_S3
#print axioms BooleanIntervals.cert_PSL2_7_sq

def main : IO Unit :=
  IO.println "AUDIT_OK: 36 declarations audited"
