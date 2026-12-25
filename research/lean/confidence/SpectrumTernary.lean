import SpectrumStar
import SpectrumExtra

/-!
# The first nonintegral transition in rank three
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

theorem incompatible {a b c d e f p q r s : Prop}
    (h₀ : shape a b c d e f) (h₁ : shape a b p d q r)
    (h₂ : shape a c p e q s) (h₃ : shape b c p f r s) (h₄ : shape d e q f r s) : False := by
  unfold shape dominant at *
  grind

theorem star_on {f : Fin n → Finset V}
    (hw : ∀ v, 0 < w v) (hr : ranked H W 3) (hc : Costly H w T)
    (hi : Injective f) (hp : ∀ i, Pure H W w T (f i)) (ht : T ≤ 11/7)
    (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    3/2 ≤ T ∧ shape (strong w (f a) (f b)) (strong w (f a) (f c)) (strong w (f a) (f d))
      (strong w (f b) (f c)) (strong w (f b) (f d)) (strong w (f c) (f d)) :=
  star hw hr hc (hp a) (hp b) (hp c) (hp d) (hi.ne hab) (hi.ne hac) (hi.ne had)
    (hi.ne hbc) (hi.ne hbd) (hi.ne hcd) ht

theorem four_lower (h : Feasible 3 T 4) : 3/2 ≤ T := by
  by_contra! hh
  obtain ⟨W,H,w,f,hw,hr,hc,hi,hp⟩ := one_system h
  exact hh.not_ge (star_on hw hr hc hi hp (by linarith) 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1

theorem no_five (ht : T ≤ 11/7) : ¬ Feasible 3 T 5 := by
  intro h
  obtain ⟨W,H,w,f,hw,hr,hc,hi,hp⟩ := one_system h
  have hh := star_on hw hr hc hi hp ht
  exact incompatible
    ((hh 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2)
    ((hh 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2)
    ((hh 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2)
    ((hh 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2)
    ((hh 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2)

theorem ternary_three (hT : 1 ≤ T) (ht : T < 3/2) : index 3 T = 3 := by
  refine le_antisymm ?_
    ((unit (by decide : 1 ≤ 3)).trans (index_mono (by decide) zero_le_one hT))
  by_contra! hn
  exact ht.not_ge (four_lower ((criterion (by decide) (zero_le_one.trans hT) (n:=3)).mp hn))

theorem ternary_four (hT : 3/2 ≤ T) (ht : T ≤ 11/7) : index 3 T = 4 := by
  apply le_antisymm
  · by_contra! hn
    exact no_five ht ((criterion (by decide) (by linarith) (n:=4)).mp hn)
  have h : 4 ≤ index 3 (3/2) := by
    simpa only [show (1:ℝ)+1/((2:ℕ):ℝ) = 3/2 by norm_num] using extra (m:=2) (by decide)
  exact h.trans (index_mono (by decide) (by norm_num) hT)

end
end Flagship.Containers.Routing.Precision.Spectrum
