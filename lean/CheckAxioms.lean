import Erdos128

-- Explicit window (main results)
#check @Erdos128.sparse_half_of_indep
#print axioms Erdos128.sparse_half_of_indep
#print axioms Erdos128.sparse_half_of_indepNum
#print axioms Erdos128.sparse_half_of_degree
#print axioms Erdos128.erdos_128_of_indepNum
#print axioms Erdos128.weighted_sparse_half_of_indep
#print axioms Erdos128.WG.window
#print axioms Erdos128.WG.MaxI.partA
#print axioms Erdos128.WG.Setup.dichotomy
#print axioms Erdos128.WG.Setup.exists_petersen
#print axioms Erdos128.WG.petersen_local
-- Dense graphs (ingredient)
#check @Erdos128.sparse_half
#print axioms Erdos128.sparse_half
#print axioms Erdos128.erdos_128_of_dense
#print axioms Erdos128.weighted_sparse_half
#print axioms Erdos128.WG.not_dense
-- Graphs homomorphic to a Vega graph
#check @Erdos128.Vega.vega_sparse_half
#print axioms Erdos128.Vega.vega_sparse_half
#print axioms Erdos128.Vega.vega_weighted_sparse_half
#print axioms Erdos128.Vega.not_dense
#print axioms Erdos128.Vega.not_P2
#print axioms Erdos128.Vega.rotation_row
