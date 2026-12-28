import QuadReduction

/-!
# An upper envelope below price six
-/

namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}
variable {K D E : Finset (Finset I)} {i j r : I} {v₀ : V}
variable {n : ℕ} {u₀ : V}

namespace Split

theorem large_row (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (hn : 32 < J.card) (hz : left W w f T J < 6) :
    ∃ Q, RowAt f J Q ∧ 12 ≤ Q.card ∧ Q.card ≤ 15 ∧
      3/2 ≤ extra W w f J Q ∧ extra W w f J Q < 2 ∧
      4 < left W w f T Q ∧ left W w f T Q < 9/2 := by
  obtain ⟨S,hs,he⟩ := exists_subset_card_eq (show 33 ≤ J.card from hn)
  have h := of_optima hw hr hc hi ho
  have hl : left W w f T S ≤ left W w f T J :=
    sub_le_sub_left (h.mono (core_anti hs)) _
  have a := focus_thirty_three hw hr hc hi ho he (hl.trans_lt hz)
  obtain ⟨v,hv,ht⟩ := a.above_third ho
  have hv' := (mem_filter.mp hv).2
  have hp := (mem_filter.mp (living_sub hs hv)).2
  have hq : 12 ≤ (omissions f S v).card := by omega
  have hb := h.twelve_separated ho (a.separated.sub hv'.sub.1) hq
  have ht' : omissions f S v ⊆ omissions f J v := by
    rw [omissions_inside hs]
    exact inter_subset_right
  have hu : 4 < left W w f T (omissions f J v) :=
    lt_of_lt_of_le hb (sub_le_sub_left (h.mono (core_anti ht')) _)
  obtain ⟨h₁,h₂,h₃⟩ := row_bounds hw hr hc hi ho hn hz hp
  exact ⟨_,hp,hq.trans (card_le_card ht'),h₁,h₂,
    by linarith only [hu,hz,left_drop (W:=W) (T:=T) (w:=w) hp (le_refl _)],hu,h₃⟩

theorem family_envelope (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (hn : 32 < J.card) (hz : left W w f T J < 6) :
    (J.card:ℝ) < 15 * (left W w f T J - 3) := by
  obtain ⟨Q,hq,_,he,_,_,hu,_⟩ := large_row hw hr hc hi ho hn hz
  have h := of_optima hw hr hc hi ho
  have ht := h.cover hq (b:=15) fun _ hR _ => by
    exact_mod_cast (row_bounds hw hr hc hi ho hn hz hR).1
  have hm : (Q.card:ℝ) ≤ 15 := by exact_mod_cast he
  linarith only [hu,ht,hm,left_drop (W:=W) (T:=T) (w:=w) hq (le_refl _)]

end Split

theorem graph_envelope (hT : 0 ≤ T) (ht : T < 6) (hn : 32 < index 2 T) :
    (index 2 T:ℝ) < 15 * (T - 3) := by
  obtain ⟨W,H,w,f,hw,hr,hc,hi,ho⟩ := one_system (realize (r:=2) (by decide) hT)
  have hv : Split.left W w f T univ ≤ T := sub_le_self _ (sum_nonneg fun v _ => (hw v).le)
  have he := Split.family_envelope hw hr hc hi ho (by simpa using hn) (hv.trans_lt ht)
  rw [card_univ,Fintype.card_fin] at he
  linarith only [he,hv]

theorem at_most_forty_four (hT : 0 ≤ T) (ht : T < 6) : index 2 T ≤ 44 := by
  by_contra! h
  have hm : (index 2 T:ℝ) < 45 := by linarith only [graph_envelope hT ht (by omega),ht]
  have : index 2 T < 45 := by exact_mod_cast hm
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum
