import JumpFamily

/-!
# Cost of an arbitrary selected list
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
theorem selected_cost {C : Finset V → Finset V} {F : Finset V → Graph V}
    {e : Finset V → ℝ} (hm : 2 ≤ m) (hw : ∀ v, 0 < w v) (hr : ranked H W (m+1)) (hc : Costly H w T)
    (hd : Zone m δ) (hl : theta m-δ ≤ T) (hu : T ≤ theta m) (ht : 6 ≤ t)
    (ha : A.card ≤ m+2) (hs : Separated H W w T δ A)
    (hf : ∀ B ∈ A, Reserve H W w T ((m:ℝ)+2) B (C B) (F B) (e B)) :
    (∑ B ∈ A, exp (-(t*e B))) ≤ ((m:ℝ)+1)+exp (-(t*(gapAt m T)))+exp (-(t*δ)) := by
  have ht' : 0 ≤ t := by linarith
  have hn (B) (hb : B ∈ A) := (hf B hb).nonneg hw hc (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  rcases ha.eq_or_lt with h|h
  case inr =>
    have h₀ : (A.card:ℝ) ≤ ((m:ℝ)+1) := by exact_mod_cast (show A.card ≤ m+1 by omega)
    exact (score_le_card ht' hn).trans (by linarith [exp_pos (-(t*δ)),exp_pos (-(t*(gapAt m T)))])
  by_cases hel : ∀ B ∈ A, e B ≤ δ
  · let σ : Fin (m+2) ≃ A := (equivFinOfCardEq h).symm
    let g (i : Fin (m+2)) := (σ i).val
    have hg (i) : g i ∈ A := (σ i).property
    have hi : Injective g := fun _ _ he => σ.injective (Subtype.ext he)
    have h₁ : (∑ i, exp (-(t*e (g i)))) = ∑ B ∈ A, exp (-(t*e B)) :=
      (σ.sum_comp (fun B => exp (-(t*e B.val)))).trans (sum_attach A (fun B => exp (-(t*e B))))
    rw [←h₁]
    refine le_trans ?_ (le_add_of_nonneg_right (exp_pos _).le)
    exact family_cost (g:=g) (f:=C ∘ g) (J:=F ∘ g) (e:=e ∘ g) hm hw hr hc hd hl hu
      (fun i => hf _ (hg i)) (fun i => (hs.1 _ (hg i)).choose_spec.1.2.1)
      (fun i => hel _ (hg i)) (fun i j hij => hs.2 _ (hg i) _ (hg j) (hi.ne hij)) ht
  push Not at hel
  obtain ⟨B,hB,hδ⟩ := hel
  have h₀ := score_le_card (e:=e) (A:=A.erase B) ht' fun D hD => hn D (mem_erase.mp hD).2
  rw [card_erase_of_mem hB,h] at h₀
  rw [show m+2-1 = m+1 by omega,Nat.cast_succ] at h₀
  rw [←sum_erase_add _ _ hB]
  exact add_le_add (h₀.trans (le_add_of_nonneg_right (exp_pos _).le))
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hδ.le ht')))

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
