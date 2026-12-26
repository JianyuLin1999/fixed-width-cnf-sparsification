import CountPotential
import CountInstall
import CountPatch

/-!
# Patching a pair of complementary omission patterns
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

open Dyad.Exact.Edit

theorem Match.edit_patch (p : Match f J P Q) (h : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hu : J ⊆ P ∪ Q)
    (hx : extra W w f J P ≤ 2) (hy : extra W w f J Q ≤ 2) :
    editPrice H W w f T P ≤ editPrice H W w f T J - extra W w f J P +
      (extra W w f J P - 1 + (extra W w f J Q - 1) +
        (extra W w f J P - mass w (bloc W f J Q)) +
        (extra W w f J Q - mass w (bloc W f J P))) / 12 := by
  have ha := p.second.in_pool (W:=W) p.first p.apart.symm
  have hb := p.first.in_pool (W:=W) p.second p.apart
  have hm := rho_install hw H pool_sub pool_sub (pools_apart hu).symm ha hb
  rw [pool_delete p.first.sub.1,pool_delete p.second.sub.1] at hm
  specialize hm (fun _ hi _ hj => p.first.bloc_isolated ho hi hj)
    (fun _ hi _ hj => p.second.bloc_isolated ho hi hj)
  have he := p.patch_four hw hr hc ho hx hy
  have hp := h.gain p.first
  have hq := h.gain p.second
  have hl := left_drop (T:=T) p.first (le_refl (extra W w f J P))
  have h₁ := vol_mono hw ha
  have h₂ := vol_mono hw hb
  unfold editPrice
  unfold vol at h₁ h₂ hm
  unfold pool at h₁ h₂ hm
  unfold extra at *
  unfold mass at *
  linarith only [hm,he,hp,hq,hl,h₁,h₂]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
