import Mathlib

abbrev wishpoolNoncentralVertex (G : Type) [Group G] :=
  {x : G // x ∉ Subgroup.center G}

def wishpoolCommutingGraph (G : Type) [Group G] :
    SimpleGraph (wishpoolNoncentralVertex G) where
  Adj x y := x ≠ y ∧ x.val * y.val = y.val * x.val
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩

noncomputable def wishpoolCNMatrix {V : Type} [Fintype V] (g : SimpleGraph V) :
    Matrix V V ℝ := by
  classical
  exact fun i j => if i = j then 0 else
    ((Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ g.Adj i k ∧ g.Adj j k)).card : ℝ)

private theorem wishpoolCNMatrixIsHermitian {V : Type} [Fintype V] (g : SimpleGraph V) :
    (wishpoolCNMatrix g).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro i j
  simp [wishpoolCNMatrix, eq_comm, and_comm, and_left_comm]

noncomputable def wishpoolCNEnergy {V : Type} [Fintype V] (g : SimpleGraph V) : ℝ := by
  classical
  let spectrum : Multiset ℝ := Finset.univ.val.map
    (RCLike.ofReal ∘ (wishpoolCNMatrixIsHermitian g).eigenvalues)
  exact (spectrum.map abs).sum

def wishpool_target_prop : Prop := by
  classical
  exact ∀ (G : Type) [Group G] [Fintype G],
    (∃ a b : G, a * b ≠ b * a) →
      wishpoolCNEnergy (wishpoolCommutingGraph G) ≤
        2 * ((Fintype.card (wishpoolNoncentralVertex G) : ℝ) - 1) *
          ((Fintype.card (wishpoolNoncentralVertex G) : ℝ) - 2)
