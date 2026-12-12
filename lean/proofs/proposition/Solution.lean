-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Graph.CommonNeighborhood.NoncentralBound

open D5.S3.Combinatorics.Graph.SubgroupGenerating.CyclicExtensionRefutation

theorem wishpool_solution : wishpool_target_prop := by
  intro G groupG finiteG nonabelian
  simpa only [wishpoolCNEnergy, graphEnergy, graphSpectrum, sub_zero] using
    D5.S3.Combinatorics.Graph.CommonNeighborhood.NoncentralBound.result G nonabelian
