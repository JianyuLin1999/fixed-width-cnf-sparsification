import NineCuts

/-!
# Counting charges on any group of remaining indices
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
theorem System.count (h : System H W w T f)
    (ha : Occurs f P) (hp : P.Nonempty) (hd : Disjoint Q P)
    (hs : ∀ R, Occurs f R → Disjoint P R → (Q ∩ R).card ≤ n) :
    (Q.card:ℝ) ≤ n * mass w (common f P) := by
  have h₁ : (Q.card:ℝ) ≤ ∑ i ∈ Q, mass w (charge f P i) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_le_sum (s:=Q) (fun i hi => h.unit ha hp (disjoint_left.mp hd hi))
  refine h₁.trans ?_
  unfold mass charge
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun v hv => ?_
  have hc := hs (row f v) ⟨v,(mem_filter.mp hv).1,rfl⟩ (mem_filter.mp hv).2
  rw [←sum_filter,show Q.filter (fun i => i ∈ row f v) = Q ∩ row f v by ext; simp,
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (h.pos v).le

theorem System.four (h : System H W w T f) :
    ∃ P : Set9, Occurs f P ∧ P.card = 4 := by
  have he : ∃ v ∈ active f, (row f v).Nonempty := by
    by_contra! hh
    apply h.inj.ne (show (0:Fin 9) ≠ 1 by decide)
    ext v
    constructor
    · intro hv
      by_contra he
      exact (show (row f v).Nonempty from ⟨1,mem_row.mpr he⟩).ne_empty (hh v (active_in f _ hv))
    intro hv
    by_contra he
    exact (show (row f v).Nonempty from ⟨0,mem_row.mpr he⟩).ne_empty (hh v (active_in f _ hv))
  obtain ⟨v,hv,hp⟩ := he
  obtain ⟨u,hu,hm⟩ := exists_max_image (active f) (fun v => (row f v).card) ⟨v,hv⟩
  let P := row f u
  have ha : Occurs f P := ⟨u,hu,rfl⟩
  have hk : 0 < P.card := (card_pos.mpr hp).trans_le (hm _ hv)
  have hd := h.limit ha
  have hb := h.bound (card_pos.mp hk)
  have hc := h.count ha (card_pos.mp hk) (show Disjoint (univ \ P) P from sdiff_disjoint)
    (n:=P.card) (by
      rintro R ⟨x,hx,rfl⟩ _
      exact (card_le_card inter_subset_right).trans (hm _ hx))
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hc
  refine ⟨P,ha,?_⟩
  have hs := h.small
  interval_cases P.card <;> norm_num [level] at hb hc <;> first | rfl | linarith

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine
