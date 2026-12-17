import WordVariance

/-!
# Distance to an arbitrary nonempty word family
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

def closeTo (A : Finset (ι → J)) (ha : A.Nonempty) (x : ι → J) :=
  (exists_min_image A (hammingDist x) ha).choose

def walks (A : Finset (ι → J)) (ha : A.Nonempty) (x : ι → J) : ℝ :=
  hammingDist x (closeTo A ha x)

variable {A : Finset (ι → J)}

omit [Fintype J] in
theorem within (ha : A.Nonempty) (x : ι → J) :
    closeTo A ha x ∈ A ∧ ∀ y ∈ A, hammingDist x (closeTo A ha x) ≤ hammingDist x y :=
  (exists_min_image A (hammingDist x) ha).choose_spec

omit [Fintype J] in
theorem inside (ha : A.Nonempty) {x : ι → J} (h : x ∈ A) : walks A ha x = 0 := by
  have h₁ := (within ha x).2 x h
  rw [hammingDist_self] at h₁
  simp [walks,Nat.eq_zero_of_le_zero h₁]

omit [Fintype J] in
theorem walks_quiet (ha : A.Nonempty) : quiet (walks A ha) := by
  intro x y i h
  have hxy : hammingDist x y ≤ 1 := by
    unfold hammingDist
    apply card_le_one_iff.mpr
    intro j l hj hl
    have a : j = i := Classical.byContradiction fun h' => (mem_filter.mp hj).2 (h j h')
    have b : l = i := Classical.byContradiction fun h' => (mem_filter.mp hl).2 (h l h')
    exact a.trans b.symm
  have h₁ := (within ha x).2 _ (within ha y).1
  have h₂ := hammingDist_triangle x y (closeTo A ha y)
  unfold walks
  exact_mod_cast show hammingDist x (closeTo A ha x) ≤ hammingDist y (closeTo A ha y) + 1
    from by omega

theorem dense_mean [Nonempty J] (ha : A.Nonempty) :
    A.card * avg (walks A ha)^2 ≤ (Fintype.card (ι → J):ℝ) * Fintype.card ι := by
  have h₁ := variance (walks_quiet ha)
  unfold avg at h₁
  rw [div_le_iff₀ (by positivity),mul_comm] at h₁
  refine le_trans (b:=∑ x ∈ A, (walks A ha x - avg (walks A ha))^2) ?_ (le_trans ?_ h₁)
  · exact le_of_eq (show A.card * avg (walks A ha)^2 =
             ∑ x ∈ A, (walks A ha x - avg (walks A ha))^2 by
        refine Eq.trans ?_ (sum_congr rfl (show ∀ x ∈ A, avg (walks A ha)^2 =
              (walks A ha x - avg (walks A ha))^2 from fun x h => by simp [inside ha h]))
        simp)
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _)

end
end Flagship.Containers.Routing.Sprinkle.Words
