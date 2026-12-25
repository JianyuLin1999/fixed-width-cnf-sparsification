import SpectrumDouble

/-!
# A plateau starting at one in every rank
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

theorem twice_of {f : I → Finset V} {L : Finset I} {i j : I}
    (hv : v₀ ∈ W) (hi : i ∈ L) (hj : j ∈ L) (hne : i ≠ j)
    (h₁ : v₀ ∈ f i) (h₂ : v₀ ∈ f j) : v₀ ∈ twice W f L :=
  mem_filter.mpr ⟨hv,i,hi,j,hj,hne,h₁,h₂⟩

theorem more_than_rank (hn : Feasible (m+1) T (m+1+1)) :
    T ≤ ((m+1:ℕ):ℝ)*(T-1) ∨ 2 ≤ ((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)-1)*(T-1) := by
  obtain ⟨W,H,w,f,hw,hr,hc,hi,hp⟩ := one_system hn
  let g (i : Fin (m+1)) := f i.succ
  let B := f 0
  have hb : Pure H W w T B := hp 0
  by_cases hx : B ⊆ univ.biUnion g
  · left
    let u (i) := B ∩ g i
    have he : B ⊆ univ.biUnion u := by
      intro v hv
      obtain ⟨i,hi,h⟩ := mem_biUnion.mp (hx hv)
      exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hv,h⟩⟩
    have hh := (mass_mono hw he).trans (mass_many hw _ _ (fun i _ =>
      common_bound hw hc hb (hp i.succ) (hi.ne (Fin.succ_ne_zero i).symm)))
    simpa only [card_univ,Fintype.card_fin,mass,hb.2.1] using hh
  right
  obtain ⟨v,hv,hn⟩ := not_subset.mp hx
  have hh : Hits (singles (twice W g univ)) (branch H B v) := by
    refine touches.mpr ?_
    intro E he
    have h₀ (i : Fin (m+1)) : ∃ u ∈ E, u ∈ g i := by
      have hv' : v ∉ f i.succ := fun h => hn (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
      obtain ⟨u,hu,h⟩ := link_touch (hp i.succ) hv' he
      exact ⟨u,hu,(mem_sdiff.mp h).1⟩
    choose z hz hg using h₀
    have h₁ : Fintype.card ↥E < Fintype.card (Fin (m+1)) := by
      rw [Fintype.card_coe,Fintype.card_fin]
      exact Nat.lt_succ_of_le (link_rank hr he)
    obtain ⟨i,j,hij,hij'⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i => (⟨z i,hz i⟩ : E)) h₁
    have heq : z i = z j := congrArg Subtype.val hij'
    exact ⟨z i,hz i,twice_of ((hp i.succ).1 (hg i))
      (mem_univ i) (mem_univ j) hij (hg i) (heq.symm ▸ hg j)⟩
  have hl : 1 ≤ mass w (twice W g univ) := by
    simpa only [sites_price,mass] using hb.link hc hw hv _ hh
  have hu := double_bound hw W univ g
    (fun i j h => common_bound hw hc (hp i.succ) (hp j.succ)
      (hi.ne ((Fin.succ_injective _).ne h)))
  rw [card_univ,Fintype.card_fin] at hu
  linarith

theorem first (hr : 1 ≤ r) (hT : 1 ≤ T)
    (hu : (r:ℝ)*((r:ℝ)-1)*(T-1) < 2) : index r T = r := by
  refine le_antisymm ?_ ((unit hr).trans (index_mono hr zero_le_one hT))
  by_contra! h
  cases r with
  | zero => omega
  | succ m =>
    have hn := (criterion hr (zero_le_one.trans hT) (n:=m+1)).mp h
    rcases more_than_rank hn with h|h
    · cases m with
      | zero => norm_num at h
      | succ m =>
        have ha : (2:ℝ) ≤ ((m+1+1:ℕ):ℝ) := by push_cast; linarith
        have hb : 1 ≤ (((m+1+1:ℕ):ℝ)-1)*(T-1) := by linarith
        have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ ((m+1+1:ℕ):ℝ) by positivity)
        linarith
    exact hu.not_ge h

end
end Flagship.Containers.Routing.Precision.Spectrum
