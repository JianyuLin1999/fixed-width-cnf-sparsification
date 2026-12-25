import NineRows

/-!
# Common cost constraints on two, three and five columns
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Nine
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}


variable {f : Fin 9 → Finset V} {P Q R₀ : Finset (Fin 9)} {i₀ j₀ : Fin 9}
def level (k : ℕ) := if 5 ≤ k then (3:ℕ) else if 3 ≤ k then 2 else if 2 ≤ k then 1 else 0

theorem System.subfamily (h : System H W w T f) (hn : n+1 ≤ P.card) :
    Feasible 2 (T - mass w (common f P)) (n+1) := by
  obtain ⟨Q,hq,hc⟩ := exists_subset_card_eq hn
  let e := (equivFinOfCardEq hc).symm
  have he : Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
  exact reduce_family h.pos h.rank h.budget (h.inj.comp he)
    (fun i => h.opt _) (fun i => common_in (hq (e i).property))

theorem System.bound (h : System H W w T f) (hp : P.Nonempty) :
    mass w (common f P) + (level P.card : ℝ) ≤ T := by
  obtain ⟨i,hi⟩ := hp
  have h₀ : mass w (common f P) ≤ T := by
    rw [←(h.opt i).2.1]
    exact sum_le_sum_of_subset_of_nonneg (common_in hi) fun v _ _ => (h.pos v).le
  have ht := sub_nonneg.mpr h₀
  by_contra! hl
  unfold level at hl
  split_ifs at hl with h₅ h₃ h₂
  · have h₂ := five_price (h.subfamily (n:=4) h₅); norm_num at hl; linarith
  · have hb := le_index ht (h.subfamily (n:=2) h₃)
    have hu := at_most_two ht (by norm_num at hl; linarith)
    omega
  · have hb := le_index ht (h.subfamily (n:=1) h₂)
    rw [below_one (by decide) ht (by norm_num at hl; linarith)] at hb
    omega
  norm_num at hl
  linarith

theorem System.limit (h : System H W w T f) (ha : Occurs f P) : P.card ≤ 4 := by
  by_contra! hp
  have hl := h.bound (card_pos.mp (by omega : 0 < P.card))
  have hn : level P.card = 3 := by simp [level,show 5 ≤ P.card by omega]
  rw [hn] at hl
  norm_num at hl
  obtain ⟨v,hv,he⟩ := ha
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
  have he' : i ∉ P := by rw [←he]; simpa using hi
  have hc := h.unit ⟨v,hv,he⟩ (card_pos.mp (by omega)) he'
  have hu : mass w (charge f P i) ≤ mass w (common f P) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => (h.pos v).le)
  linarith [h.small]

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine
