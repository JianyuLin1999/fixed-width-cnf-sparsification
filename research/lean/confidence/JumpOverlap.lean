import JumpValue

/-!
# Accounting for two incidences at every shared site
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
variable {A : I → Finset V}

theorem counted_twice (hw : ∀ v, 0 < w v) (W : Finset V) (L : Finset I)
    (A : I → Finset V) :
    2 * mass w (twice W A L) ≤
      ∑ i ∈ L, (mass w (A i) - mass w (own L A i)) := by
  let D := twice W A L
  have h₁ : 2 * mass w D ≤ ∑ i ∈ L, mass w (D ∩ A i) := by
    have hf (i : I) : mass w (D ∩ A i) = ∑ v ∈ D, if v ∈ A i then w v else 0 := by
      unfold mass
      rw [show D ∩ A i = D.filter (fun v => v ∈ A i) by ext; simp,sum_filter]
    simp only [hf]
    unfold mass
    rw [mul_sum,sum_comm]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨_,i,hi,j,hj,hij,ha,hb⟩ := mem_filter.mp hv
    have hs : ({i,j} : Finset I) ⊆ L := insert_subset hi (singleton_subset_iff.mpr hj)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun i =>
      if v ∈ A i then w v else 0) hs (fun _ _ _ => by split; exact (hw v).le; exact le_rfl))
    simp [hij,ha,hb,two_mul]
  refine h₁.trans (sum_le_sum fun i _ => ?_)
  have hs : D ∩ A i ⊆ A i ∩ (L.erase i).biUnion A := by
    intro v hv
    obtain ⟨hm,h₁⟩ := mem_inter.mp hv
    obtain ⟨_,j,hj,k,hk,hjk,ha,hb⟩ := mem_filter.mp hm
    refine mem_inter.mpr ⟨h₁,mem_biUnion.mpr ?_⟩
    by_cases he : i = k
    · subst i
      exact ⟨_,mem_erase.mpr ⟨hjk,hj⟩,ha⟩
    exact ⟨_,mem_erase.mpr ⟨Ne.symm he,hk⟩,hb⟩
  unfold own
  linarith only [mass_mono hw hs,mass_split (A i) ((L.erase i).biUnion A) w]

theorem private_lower (hw : ∀ v, 0 < w v) (hi : i₀ ∈ L)
    (hs : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → mass w (A i ∩ A j) ≤ ε)
    (hε : 0 ≤ ε) :
    mass w (A i₀) - L.card * ε ≤ mass w (own L A i₀) := by
  have hh := shared_bound hw (L.erase i₀) A (A i₀)
  have he (j) (hj : j ∈ L.erase i₀) :=
    hs j (mem_of_mem_erase hj) i₀ hi (mem_erase.mp hj).1
  have hn := hh.trans (sum_le_sum he)
  rw [sum_const,nsmul_eq_mul] at hn
  have hc : ((L.erase i₀).card:ℝ) ≤ L.card := by exact_mod_cast card_le_card (erase_subset _ _)
  unfold own
  linarith only [mass_split (A i₀) ((L.erase i₀).biUnion A) w, hn,
    mul_le_mul_of_nonneg_right hc hε]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
