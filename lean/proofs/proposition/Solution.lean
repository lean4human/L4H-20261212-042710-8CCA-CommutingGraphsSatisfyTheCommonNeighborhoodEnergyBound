-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Graph.CommonNeighborhood.NoncentralBound

open Matrix Finset
open D5.S3.Combinatorics.Graph.CommonNeighborhood
open D5.S3.Combinatorics.Graph.SubgroupGenerating.CyclicExtensionRefutation

section

attribute [local instance] Classical.propDecidable Classical.decEq

private theorem wishpoolCNMatrix_eq_square_sub_degree {V : Type} [Fintype V]
    (g : SimpleGraph V) :
    wishpoolCNMatrix g = g.adjMatrix ℝ * g.adjMatrix ℝ - g.degMatrix ℝ := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp [wishpoolCNMatrix, SimpleGraph.degMatrix, g.adjMatrix_mul_self_apply_self]
  · have hdegree : g.degMatrix ℝ i j = 0 := by
      simp [SimpleGraph.degMatrix, hij]
    simp only [wishpoolCNMatrix, if_neg hij, Matrix.sub_apply, hdegree, sub_zero,
      Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hik : g.Adj i k <;> by_cases hjk : g.Adj j k
    · have hki := (g.ne_of_adj hik).symm
      have hkj := (g.ne_of_adj hjk).symm
      simp [hik, hjk, g.adj_comm, hki, hkj]
    · simp [hik, hjk, g.adj_comm]
    · simp [hik, hjk, g.adj_comm]
    · simp [hik, hjk, g.adj_comm]

private theorem wishpoolCNEnergy_eq_graphEnergy {V : Type} [Fintype V]
    (g : SimpleGraph V) : wishpoolCNEnergy g = graphEnergy g .commonNeighbour := by
  classical
  let A := g.adjMatrix ℝ
  have hSquare : (A * A).PosSemidef := by
    simpa [A, (g.isHermitian_adjMatrix ℝ).eq] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hDegree : (g.degMatrix ℝ).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => Nat.cast_nonneg (g.degree i)
  have hTarget (M : Matrix V V ℝ) (hM : M.IsHermitian)
      (hMatrix : wishpoolCNMatrix g = M) :
      wishpoolCNEnergy g = ∑ i, |hM.eigenvalues i| := by
    subst M
    simp [wishpoolCNEnergy, Multiset.map_map, Function.comp_def]
  have hUpstreamMatrix := NoncentralBound.common_neighbour_eq_square_sub_degree g
  have hUpstream : graphEnergy g .commonNeighbour =
      ∑ i, |(hSquare.isHermitian.sub hDegree.isHermitian).eigenvalues i| := by
    simp [graphEnergy, graphSpectrum, sourceMatrix, hUpstreamMatrix, A,
      Multiset.map_map, Function.comp_def]
  rw [hUpstream]
  exact hTarget (A * A - g.degMatrix ℝ) (hSquare.isHermitian.sub hDegree.isHermitian)
    (wishpoolCNMatrix_eq_square_sub_degree g)

private theorem wishpoolBoundOfGraphEnergy {V : Type} [sourceFintype : Fintype V]
    (g : SimpleGraph V)
    (bound : graphEnergy g .commonNeighbour ≤
      2 * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2))
    (targetFintype : Fintype V) :
    @wishpoolCNEnergy V targetFintype g ≤
      2 * ((@Fintype.card V targetFintype : ℝ) - 1) *
        ((@Fintype.card V targetFintype : ℝ) - 2) := by
  have instances_eq : targetFintype = sourceFintype := Subsingleton.elim _ _
  subst targetFintype
  rw [wishpoolCNEnergy_eq_graphEnergy]
  exact bound

theorem wishpool_solution : wishpool_target_prop := by
  intro G groupG finiteG nonabelian
  have hGraph : wishpoolCommutingGraph G = NoncentralBound.commutingGraph G := rfl
  rw [hGraph]
  exact @wishpoolBoundOfGraphEnergy (wishpoolNoncentralVertex G) _
    (NoncentralBound.commutingGraph G) (NoncentralBound.result G nonabelian) _

end
