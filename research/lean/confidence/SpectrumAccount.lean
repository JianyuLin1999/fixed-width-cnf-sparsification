import SpectrumPayment

/-!
# Accounting for the seven noncommon classes in a cover
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem split_cells (w : V → ℝ) (B D F S : Finset V) :
    mass w (solo B D F S) + mass w (duo B D F S) + mass w (duo B F D S) +
      mass w (duo B S D F) + mass w (trio D B F S) + mass w (trio F B D S) +
      mass w (trio S B D F) + mass w (B ∩ D ∩ F ∩ S) = mass w B := by
  have h₁ := mass_split B D w
  have h₂ := mass_split (B \ D) F w
  have h₃ := mass_split (B ∩ D) F w
  have h₄ := mass_split ((B \ D) \ F) S w
  have h₅ := mass_split ((B \ D) ∩ F) S w
  have h₆ := mass_split ((B ∩ D) \ F) S w
  have h₇ := mass_split ((B ∩ D) ∩ F) S w
  have hx (A C E : Finset V) : A \ C ∩ E = (A ∩ E) \ C := by ext; simp; tauto
  have hy (A C E : Finset V) : (A \ C) \ E = A \ (C ∪ E) := by ext; simp; tauto
  simp only [hx,hy,union_assoc] at h₂ h₃ h₄ h₅ h₆ h₇
  unfold solo duo trio
  simp only [union_assoc]
  linarith

theorem charges (hw : ∀ v, 0 < w v) (hb : Pure H W w T B)
    (D F S : Finset V) (ht : T ≤ 11/7) :
    mass w (solo B D F S) + mass w (duo B D F S) + mass w (duo B F D S) +
      mass w (duo B S D F) + mass w (trio D B F S) + mass w (trio F B D S) +
      mass w (trio S B D F) ≤ 11/7 := by
  have h₁ := split_cells w B D F S
  have h₂ : mass w B = T := hb.2.1
  linarith [mass_nn hw (B ∩ D ∩ F ∩ S)]

theorem duo_range (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hb : Pure H W w T B) (hd : Pure H W w T D)
    (hne : B ≠ D) (F S : Finset V) (ht : T ≤ 11/7) :
    0 ≤ mass w (duo B D F S) ∧ mass w (duo B D F S) ≤ 4/7 := by
  exact ⟨mass_nn hw _,(mass_mono hw sdiff_subset).trans
    ((common_bound hw hc hb hd hne).trans (by linarith))⟩

theorem trio_range (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hb : Pure H W w T B) (hd : Pure H W w T D)
    (hne : B ≠ D) (F S : Finset V) (ht : T ≤ 11/7) :
    0 ≤ mass w (trio S B D F) ∧ mass w (trio S B D F) ≤ 4/7 := by
  exact ⟨mass_nn hw _,(mass_mono hw (sdiff_subset.trans inter_subset_left)).trans
    ((common_bound hw hc hb hd hne).trans (by linarith))⟩

end
end Flagship.Containers.Routing.Precision.Spectrum
