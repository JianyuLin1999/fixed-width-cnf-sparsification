import QuadSevenAxes

/-!
# Exclusion of a seven-trace on thirteen labels
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

theorem Family.quad_seven (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hs : Separated w f P) (hp : P.card = 13) (hz : left W w f T P < 9/2)
    (hu : ∀ R, RowAt f P R → R.card ≤ 7) (hq : RowAt f P Q) (he : Q.card = 7)
    (ht : ∀ l ∈ P \ Q, ∀ p ∈ Q, ∃ R, RowAt f Q R ∧ p ∈ R ∧ through W f Q R l) : False := by
  have h₀ : left W w f T Q < 7/2 := by linarith only [hz,a.price_drop hq]
  have h₁ := a.quad_seven_model ho (hs.sub hq.sub.1) he h₀
  obtain ⟨E,hE,h₃,hb⟩ := a.quad_seven_special ho (hs.sub hq.sub.1) he h₀
  have h₂ := a.quad_seven_pure hw hr hc ho hp hz hq he hE h₃ hb
  obtain ⟨g,b⟩ := h₁.model ho
  have s : SevenLocal H W w f T P Q g := ⟨ho,by linarith only [hz],hq,h₂,h₁,b⟩
  have h := s.four hu ht
  rw [card_sdiff_of_subset hq.sub.1,hp,he] at h
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
