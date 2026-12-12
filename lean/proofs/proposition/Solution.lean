-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Graph.CommonNeighborhood.NoncentralBound

private theorem commutingGraph_eq (G : Type) [Group G] :
    wishpoolCommutingGraph G =
      D5.S3.Combinatorics.Graph.CommonNeighborhood.NoncentralBound.commutingGraph G := by
  rfl

private theorem cnEnergy_eq {V : Type} [Fintype V] (g : SimpleGraph V) :
    wishpoolCNEnergy g =
      D5.S3.Combinatorics.Graph.SubgroupGenerating.CyclicExtensionRefutation.graphEnergy
        g .commonNeighbour := by
  classical
  have hm : wishpoolCNMatrix g =
      D5.S3.Combinatorics.Graph.SubgroupGenerating.CyclicExtensionRefutation.commonNeighbourMatrix g := by
    rfl
  simp [wishpoolCNEnergy,
    D5.S3.Combinatorics.Graph.SubgroupGenerating.CyclicExtensionRefutation.graphEnergy,
    D5.S3.Combinatorics.Graph.SubgroupGenerating.CyclicExtensionRefutation.graphSpectrum,
    D5.S3.Combinatorics.Graph.SubgroupGenerating.CyclicExtensionRefutation.sourceMatrix,
    hm]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro G _ _ hG
  rw [commutingGraph_eq, cnEnergy_eq]
  exact D5.S3.Combinatorics.Graph.CommonNeighborhood.NoncentralBound.result G hG
