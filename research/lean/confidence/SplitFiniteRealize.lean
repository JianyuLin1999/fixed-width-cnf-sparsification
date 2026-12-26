import SplitFiniteClone

/-!
# A simple graph on unit copies realizes each trimmed family
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

variable [Fintype I] {p : Fin n → V}

/-- Two distinct vertices are adjacent precisely when no chosen independent
set contains both of them. -/
def neverTogether (p : Fin n → V) (f : I → Finset V) (a b : Fin n) :=
  a ≠ b ∧ ∀ i, p a ∈ f i ∨ p b ∈ f i

def copySet (p : Fin n → V) (f : I → Finset V) (i : I) :=
  univ.filter fun a => p a ∉ f i

omit [DecidableEq V] [Fintype I] in
theorem neverTogether_symm (p : Fin n → V) (f : I → Finset V) :
    ∀ a b, neverTogether p f a b → neverTogether p f b a :=
  fun _ _ h => ⟨h.1.symm, fun i => (h.2 i).symm⟩

theorem GridWitness.distance (r : GridWitness U w f m k) (hk : 0 < k)
    (hp : ∀ S ⊆ U, ((univ.filter fun a => p a ∈ S).card:ℝ) = k * mass w S)
    (hne : i ≠ j) : k < (copySet p f i \ copySet p f j).card := by
  have he : copySet p f i \ copySet p f j =
      (univ.filter fun a => p a ∈ f j \ f i) := by
    ext a
    simp [copySet,and_comm]
  have ht := r.sep j (mem_univ _) i (mem_univ _) hne.symm
  have hh : (k:ℝ) < (copySet p f i \ copySet p f j).card := by
    rw [he,hp _ (sdiff_subset.trans (r.inside j))]
    simpa using mul_lt_mul_of_pos_left ht (show 0 < (k:ℝ) by exact_mod_cast hk)
  exact_mod_cast hh

theorem GridWitness.copySet_size (r : GridWitness U w f m k) (hk : 0 < k)
    (hp : ∀ S ⊆ U, ((univ.filter fun a => p a ∈ S).card:ℝ) = k * mass w S) :
    (univ.image (copySet p f)).card = 2^m+1 := by
  have hi : Injective (copySet p f) := by
    intro i j he
    by_contra hn
    have hh := r.distance hk hp hn
    rw [sdiff_eq_empty_iff_subset.mpr he.subset,card_empty] at hh
    omega
  rw [card_image_of_injective _ hi,card_univ,r.size]

theorem GridWitness.dominating (r : GridWitness U w f m k) (hk : 0 < k)
    (hu : ∀ a, p a ∈ U)
    (hp : ∀ S ⊆ U, ((univ.filter fun a => p a ∈ S).card:ℝ) = k * mass w S) :
    DominatingIndependent univ (neverTogether p f) k (k*(m+1)-1)
      (univ.image (copySet p f)) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hm (a : Fin n) (i : I) : a ∈ univ \ copySet p f i ↔ p a ∈ f i := by
    simp [copySet]
  refine ⟨fun _ _ => subset_univ _,?_,?_,?_⟩
  · intro X hX
    obtain ⟨i,_,rfl⟩ := mem_image.mp hX
    intro a ha b hb hr
    exact (hr.2 i).elim (mem_filter.mp ha).2 (mem_filter.mp hb).2
  · intro X hX
    obtain ⟨i,_,rfl⟩ := mem_image.mp hX
    intro a ha
    have hv := (hm a i).mp ha
    obtain ⟨j,hj⟩ := r.absent _ (hu a)
    let S := core U f (omissions f univ (p a)) \ f i
    have ht : 1 ≤ mass w S := r.family.unit univ i (mem_univ _) (p a) hv
      ⟨j,mem_omissions.mpr ⟨mem_univ _,hj⟩⟩
    have hs : S ⊆ U := fun _ h => (mem_core.mp (mem_sdiff.mp h).1).1
    have he : k ≤ (univ.filter fun b => p b ∈ S).card := by
      have ht' := mul_le_mul_of_nonneg_left ht hk'.le
      rw [mul_one,←hp S hs] at ht'
      exact_mod_cast ht'
    refine he.trans (card_le_card ?_)
    intro b hb
    obtain ⟨hb,hbi⟩ := mem_sdiff.mp (mem_filter.mp hb).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hbi⟩,
      fun he => hbi (he ▸ hv),?_⟩
    intro l
    exact or_iff_not_imp_left.mpr fun hn =>
      core_in (mem_omissions.mpr ⟨mem_univ l,hn⟩) hb
  intro X hX
  obtain ⟨i,_,rfl⟩ := mem_image.mp hX
  have he : univ \ copySet p f i = univ.filter fun a => p a ∈ f i := by
    ext a
    simp [hm]
  rw [he]
  have hh : (((univ.filter fun a => p a ∈ f i).card):ℝ) + 1 ≤ k*(m+1) := by
    rw [hp _ (r.inside i)]
    have ht := mul_le_mul_of_nonneg_left (r.family.weight i) hk'.le
    rw [mul_sub,mul_one_div,div_self hk'.ne'] at ht
    linarith
  have ht : (univ.filter fun a => p a ∈ f i).card + 1 ≤ k*(m+1) := by exact_mod_cast hh
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
