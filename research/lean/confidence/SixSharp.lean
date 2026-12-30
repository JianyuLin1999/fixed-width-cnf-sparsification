import SixSpectrum

/-!
# Sharpness of the residual bound and the size of an obstruction
-/

namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J : Finset I}

namespace Split

/-- A formulation with no auxiliary label set or assumptions on its complement. -/
theorem cover_family_six (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (C : Finset (Finset V))
    (ho : ∀ B ∈ C, B ⊆ W ∧ (∑ v ∈ B, w v) = T ∧ (∀ E ∈ H, ∃ v ∈ E, v ∈ B))
    (hn : 33 ≤ C.card) :
    6 ≤ T - ∑ v ∈ W with (∀ B ∈ C, v ∈ B), w v := by
  let f : C → Finset V := Subtype.val
  have hp (i : C) : Pure H W w T (f i) := by
    obtain ⟨h₁,h₂,h₃⟩ := ho i i.property
    exact ⟨h₁,h₂,touches.mpr h₃⟩
  have he : core W f univ = W.filter (fun v => ∀ B ∈ C, v ∈ B) := by
    ext v
    simp [f,Subtype.forall]
  have hz := residual_six hw hr hc (f:=f) Subtype.val_injective hp (J:=univ) (by simpa using (show 32 < C.card from hn))
  rw [left,he] at hz
  exact hz

theorem empty_at_six (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w 6)
    (hi : Injective f) (ho : ∀ i, Pure H W w 6 (f i))
    (hn : 32 < J.card) : core W f J = ∅ := by
  have h := residual_six hw hr hc hi ho hn
  unfold left mass at h
  by_contra ht
  have hp := sum_pos (fun v (_ : v ∈ core W f J) => hw v) (nonempty_iff_ne_empty.mpr ht)
  linarith only [h,hp]

/-- One graph realizes equality on every subfamily of at least 33 labels. -/
theorem sharp_six :
    ∃ (W : Finset (Row 64)) (H : Graph (Row 64)) (w : Row 64 → ℝ) (f : Fin 64 → Finset (Row 64)),
    (∀ v, 0 < w v) ∧ ranked H W 2 ∧ Costly H w 6 ∧ Injective f ∧
    (∀ i, Pure H W w 6 (f i)) ∧ ∀ J : Finset (Fin 64), 32 < J.card →
      core W f J = ∅ ∧ left W w f 6 J = 6 := by
  have hn : Feasible 2 6 64 := (criterion (by decide) (by norm_num) (n:=63)).mp
    (powers (r:=2) (m:=6) (by decide) (by norm_num))
  obtain ⟨W,H,w,f,hw,hr,hc,hi,ho⟩ := one_system hn
  refine ⟨W,H,w,f,hw,hr,hc,hi,ho,fun J hj => ?_⟩
  have he := empty_at_six hw hr hc hi ho hj
  exact ⟨he,by simp [left,mass,he]⟩

theorem Failure.sixty_five {m : ℕ} (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) : 64 < J.card := by
  have h := residual_six hw hr hc a.fam.inj ho (a.thirty_three hw hr hc ho)
  have hm : 6 ≤ m := by
    have ht : (5:ℝ) < m := by linarith only [a.cap,h]
    exact_mod_cast ht
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (n:=2) (by decide) hm) a.size

/-- The bound on the number of omissions is independent of the price. -/
theorem rareRows.twenty_one (h : rareRows W f J 21) (hw : ∀ v, 0 < w v)
    (hr : ranked H W 2) (hc : Costly H w T) (hf : Injective f)
    (ho : ∀ i, Pure H W w T (f i)) : J.card ≤ 2^⌊left W w f T J⌋₊ := by
  by_contra! hn
  obtain ⟨_,_,P,hs,a,_⟩ := (of_optima hw hr hc hf ho).focus (Nat.lt_floor_add_one _) hn
  obtain ⟨v,hv,he⟩ := a.above_third ho
  have := a.sixty_five hw hr hc ho
  have := h.restrict hs v hv
  omega

end Split

end
end Flagship.Containers.Routing.Precision.Spectrum
