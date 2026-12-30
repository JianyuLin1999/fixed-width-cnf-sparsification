import SixtyFiveRows

/-!
# The sixty-five-label exclusion at price twenty thirds
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

theorem Failure.exclude_thirds {m : ℕ} (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hz : left W w f T J ≤ 20/3) (hn : 65 ≤ J.card) : False := by
  have hz' : left W w f T J < 7 := by linarith only [hz]
  obtain ⟨P,hp,h₁⟩ := a.twenty_five hw hr hc ho hz hn
  have h₂ : P.card ≤ 32 := by
    by_contra! h
    linarith only [hz,a.fam.price_drop hp,residual_six hw hr hc a.fam.inj ho h]
  have h₃ := seventeen_residual hw hr hc a.fam.inj ho (J:=P) (by omega)
  have hl := left_drop (W:=W) (w:=w) (T:=T) hp (le_refl _)
  obtain ⟨Q,hq,hd,hm,hb⟩ := a.fam.max_disjoint hp
  have p : (P.card:ℝ) ≤ 32 := by exact_mod_cast h₂
  have n : (65:ℝ) ≤ J.card := by exact_mod_cast hn
  have q : (0:ℝ) ≤ Q.card := by positivity
  have hq₀ : 20 ≤ Q.card := by
    by_contra! h
    have ht : (Q.card:ℝ) ≤ 19 := by exact_mod_cast (show Q.card ≤ 19 by omega)
    have hu : extra W w f J P ≤ 5/3 := by linarith only [h₃,hz,hl]
    linarith only [ht,hb,n,p,mul_le_mul_of_nonneg_right hu q]
  have hq₁ (hx : extra W w f J P ≤ 3/2) : 23 ≤ Q.card ∨
      (32 = P.card ∧ extra W w f J P = 3/2) := by
    by_cases h : 23 ≤ Q.card
    · exact Or.inl h
    have ht : (Q.card:ℝ) ≤ 22 := by exact_mod_cast (show Q.card ≤ 22 by omega)
    have he : (32:ℝ) = P.card := by
      linarith only [ht,hb,n,p,mul_le_mul_of_nonneg_right hx q]
    exact Or.inr ⟨by exact_mod_cast he,by
      linarith only [hb,n,p,hx,mul_le_mul_of_nonneg_left ht
        (show 0 ≤ extra W w f J P by linarith only [a.fam.gain hp])]⟩
  have hx : 3/2 ≤ extra W w f J P := by
    by_contra! h
    have hq' : 23 ≤ Q.card := (hq₁ h.le).resolve_right (fun e => h.ne e.2)
    exact a.fam.no_cheap_large hw hr hc ho hz hn a.separated hp h₁ h₂ hq hd hq' hm h
  have hy : left W w f T P ≤ 31/6 := by linarith only [hx,hz,hl]
  have hj := seventeen_residual hw hr hc a.fam.inj ho (J:=Q) (by omega)
  have hk₀ := left_drop (W:=W) (w:=w) (T:=T) hq (le_refl _)
  have hy' : extra W w f J Q ≤ 5/3 := by linarith only [hj,hz,hk₀]
  obtain ⟨k,hk⟩ := a.fam.outside_two hw hr hc ho hz' hn hp hq
  have hp' : (25:ℝ) ≤ P.card := by exact_mod_cast h₁
  have he : 1/3 ≤ 2-extra W w f J Q := by linarith only [hy']
  obtain ⟨X,hX,hd',hkX,hA,hl',hu⟩ := a.fam.exterior_trace hw hr hc ho hz' hp hq hd
    hk (by omega) (d:=8) (by
      push_cast
      linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) P.card),hp'])
  have hx' : ¬X ⊆ P := fun g => (mem_sdiff.mp hk).2 (mem_union_left _ (g hkX))
  obtain ⟨h₄,h₅⟩ := a.fam.small_outside hw hr hc ho hz' hp hq hX hd hd' hx' hA rfl
    hl' (a.separated.sub hp.sub.1) hy hy'
  have ht : left W w f T P < 31/6 ∨ extra W w f J Q < 5/3 := by
    rcases hx.eq_or_lt with e|t
    · have hq' : 23 ≤ Q.card := (hq₁ e.ge).resolve_right (fun h => by have := h.1;omega)
      have hu := a.fam.twenty_three_separated hw hr hc ho (a.separated.sub hq.sub.1) hq'
      exact Or.inr (by linarith only [hu,hk₀,hz])
    exact Or.inl (by linarith only [hz,hl,t])
  have := h₅ ht
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
