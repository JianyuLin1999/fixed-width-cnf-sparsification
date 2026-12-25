import JumpThreshold

/-!
# The star of optimal columns at the critical price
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
variable {C : I → Finset V} {o : I}

/-- All weight outside the center is in disjoint unit tails. -/
def Star (L : Finset I) (w : V → ℝ) (C : I → Finset V) (o : I) (T : ℝ) : Prop :=
  (∀ i ∈ L.erase o, mass w (C i ∩ C o) = T-1 ∧ mass w (C i \ C o) = 1) ∧
  (∀ i ∈ L.erase o, ∀ j ∈ L.erase o, i ≠ j →
    mass w (C i ∩ C j) = 0 ∧ mass w ((C i \ C o) ∩ (C j \ C o)) = 0)

theorem lengths (ho : o ∈ L) (hw : ∀ v, 0 < w v) (hk : L.card = r+1)
    (hc : Costly H w T) (hi : Injective C) (hp : ∀ i ∈ L, Pure H W w T (C i))
    (ht : (r:ℝ)*(T-1) ≤ T) (he : C o ⊆ (L.erase o).biUnion C) (i : I)
    (h : i ∈ L.erase o) : mass w (C i ∩ C o) = T-1 ∧ mass w (C i \ C o) = 1 := by
  have hall (j) (hj : j ∈ L.erase o) :=
    common_bound hw hc (hp _ (mem_of_mem_erase hj)) (hp o ho) (hi.ne (mem_erase.mp hj).1)
  have h₁ := exhausted ho hw hk hc hi hp he
  have h₂ : (∑ j ∈ L.erase o, mass w (C j ∩ C o)) = ∑ _ ∈ L.erase o, (T-1) := by
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem ho,hk,Nat.add_sub_cancel]
    exact le_antisymm h₁.2 (ht.trans h₁.1)
  have h₃ := (sum_eq_sum_iff_of_le hall).mp h₂ i h
  refine ⟨h₃,?_⟩
  have h₄ : mass w (C i) = T := (hp _ (mem_of_mem_erase h)).2.1
  linarith [mass_split (C i) (C o) w]

theorem tails (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hb : Pure H W w T B) (hd : Pure H W w T D) (hf : Pure H W w T F)
    (hbd : B ≠ D) (hbf : B ≠ F) (hdf : D ≠ F)
    (hz : mass w (D ∩ F ∩ B) = 0) (ht : T < 2) (hd' : mass w (D \ B) = 1) (hf' : mass w (F \ B) = 1) :
    mass w (D ∩ F) = 0 ∧ mass w ((D \ B) ∩ (F \ B)) = 0 := by
  have hl := link_pair hw hc hb hd hf hbd hbf ht
  have hu := common_bound hw hc hd hf hdf
  have h₁ := mass_split (D \ B) (F \ B) w
  have h₂ := mass_split (F \ B) (D \ B) w
  rw [inter_comm] at h₂
  have h₃ := mass_mono hw (show (D \ B) ∩ (F \ B) ⊆ D ∩ F from
    inter_subset_inter sdiff_subset sdiff_subset)
  have h₀ := mass_nn hw ((D \ B) ∩ (F \ B))
  have he : mass w ((D \ B) ∩ (F \ B)) = 0 := by
    by_contra h
    have h' := lt_of_le_of_ne h₀ (Ne.symm h)
    rw [show mass w ((D \ B) \ (F \ B)) = 1 - mass w ((D \ B) ∩ (F \ B)) by linarith,
      show mass w ((F \ B) \ (D \ B)) = 1 - mass w ((D \ B) ∩ (F \ B)) by linarith] at hl
    nlinarith [mul_pos h' (show 0 < 1 - mass w ((D \ B) ∩ (F \ B)) by linarith)]
  refine ⟨?_,he⟩
  have hx := mass_split (D ∩ F) B w
  rw [show (D ∩ F) \ B = (D \ B) ∩ (F \ B) by ext; simp; tauto] at hx
  linarith

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
