import Typical

/-!
# Disjoint blocks in a family of subsets

All counts use unordered subsets. In particular, picking blocks
sequentially never introduces a collision correction.
-/
namespace Typical.Blocks
open Finset
open scoped Classical
noncomputable section
variable {V G : Type*} [DecidableEq V] [AddCommMonoid G]
variable {p m j : ℕ}

theorem sum_split {F A : Finset (Finset V)} {B : Finset V → Finset (Finset V)}
    (h : ∀ U T, U ∈ A ∧ T ∈ B U ↔
      Disjoint U T ∧ U.card = p ∧ U ∪ T ∈ F)
    (g : Finset V → Finset V → G) :
    (∑ X ∈ F, ∑ U ∈ X.powersetCard p, g U (X \ U)) =
      ∑ U ∈ A, ∑ T ∈ B U, g U T := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2,x.1 \ x.2⟩)
    (fun y _ => ⟨y.1 ∪ y.2,y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨X,U⟩ hX
    obtain ⟨hx,hu⟩ := mem_sigma.mp hX
    have hup := mem_powersetCard.mp (show U ∈ X.powersetCard p from hu)
    apply mem_sigma.mpr
    exact (h U _).mpr ⟨disjoint_sdiff,hup.2,by rw [union_sdiff_of_subset hup.1]; exact hx⟩
  · rintro ⟨U,T⟩ hu
    obtain ⟨_,hp,hm⟩ := (h U T).mp (mem_sigma.mp hu)
    exact mem_sigma.mpr ⟨hm,mem_powersetCard.mpr ⟨subset_union_left,hp⟩⟩
  · rintro ⟨X,U⟩ hx
    have hs := (mem_powersetCard.mp
      (show U ∈ X.powersetCard p from (mem_sigma.mp hx).2)).1
    simp only [union_sdiff_of_subset hs]
  · rintro ⟨U,T⟩ hu
    have hd := ((h U T).mp (mem_sigma.mp hu)).1
    simp only [union_sdiff_cancel_left hd]
  · intros
    rfl

theorem sum_complement (X : Finset V) (p : ℕ) (hp : p ≤ X.card)
    (g : Finset V → G) :
    ∑ U ∈ X.powersetCard p, g (X \ U) =
      ∑ U ∈ X.powersetCard (X.card-p), g U := by
  refine sum_bij' (fun U _ => X \ U) (fun T _ => X \ T) ?_ ?_ ?_ ?_ ?_
  · intro U hu
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hs,hc]⟩
  · intro T ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hs,hc]; omega⟩
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · intros
    rfl

theorem superset_family {U X : Finset V} (hu : U ⊆ X) (hp : U.card ≤ p) :
    (X.powersetCard p).filter (fun Y => U ⊆ Y) =
    ((X \ U).powersetCard (p-U.card)).image (fun T => U ∪ T) := by
  ext Y
  constructor
  · intro hy
    obtain ⟨hy,hs⟩ := mem_filter.mp hy
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hy
    exact mem_image.mpr ⟨Y \ U,mem_powersetCard.mpr ⟨sdiff_subset_sdiff h₁ Subset.rfl,
      by rw [card_sdiff_of_subset hs,h₂]⟩, union_sdiff_of_subset hs⟩
  · intro hy
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hy
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    have hd : Disjoint U T := disjoint_sdiff.mono_right hs
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hu (hs.trans sdiff_subset),
      by rw [card_union_of_disjoint hd,hc]; omega⟩, subset_union_left⟩

theorem superset_count {U X : Finset V} (hu : U ⊆ X) (hp : U.card ≤ p) :
    ((X.powersetCard p).filter (fun Y => U ⊆ Y)).card =
      (X.card - U.card).choose (p-U.card) := by
  rw [superset_family hu hp,card_image_of_injOn,card_powersetCard,card_sdiff_of_subset hu]
  intro T ht T' ht' he
  have h₁ : Disjoint U T := disjoint_sdiff.mono_right (mem_powersetCard.mp ht).1
  have h₂ : Disjoint U T' := disjoint_sdiff.mono_right (mem_powersetCard.mp ht').1
  have hh : (U ∪ T) \ U = (U ∪ T') \ U := congrArg (fun W => W \ U) he
  rwa [union_sdiff_cancel_left h₁,union_sdiff_cancel_left h₂] at hh

/-! ## Missing edges in a uniformly chosen subset -/

variable {n k : ℕ}

def missing (D : Graph n k) (X : Point n) := (misses (edges n k) D X : ℝ)

theorem missing_eq (D : Graph n k) (X : Point n) :
    missing D X = ∑ _e ∈ edges n k X \ D, (1:ℝ) := by
  simp [missing,misses]

theorem missing_sum (D : Graph n k) (X : Point n) (hk : k ≤ p) :
    ∑ U ∈ X.powersetCard p, missing D U =
      ((X.card-k).choose (p-k) : ℝ) * missing D X := by
  have compat (U : Point n) (hU : U ∈ X.powersetCard p) :
      missing D U = ∑ e ∈ edges n k X \ D, if e.val ⊆ U then (1:ℝ) else 0 := by
    rw [missing_eq,← sum_filter]
    have he : edges n k U \ D = (edges n k X \ D).filter (fun e => e.val ⊆ U) := by
      ext e
      simp only [edges,mem_filter,mem_sdiff,mem_univ,true_and]
      exact ⟨fun h => ⟨⟨h.1.trans (mem_powersetCard.mp hU).1,h.2⟩,h.1⟩,
        fun h => ⟨h.2,h.1.2⟩⟩
    rw [he]
  rw [sum_congr rfl compat, sum_comm, missing_eq, mul_sum]
  refine sum_congr rfl fun e he => ?_
  have hs : e.val ⊆ X := (mem_filter.mp (mem_sdiff.mp he).1).2
  have hc := (mem_powersetCard.mp e.property).2
  rw [sum_boole,superset_count hs (hc.le.trans hk),hc,mul_one]

def density (D : Graph n k) (X : Point n) : ℝ :=
  missing D X / X.card.choose k

theorem density_sum (D : Graph n k) (X : Point n) (hk : k ≤ p) :
    ∑ U ∈ X.powersetCard p, density D U =
      (X.card.choose p:ℝ) * density D X := by
  by_cases hn : p ≤ X.card
  · have hp : (0:ℝ) < p.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
    have hx : (0:ℝ) < X.card.choose k := Nat.cast_pos.mpr (Nat.choose_pos (hk.trans hn))
    have heq : (X.card.choose p:ℝ) * p.choose k =
        X.card.choose k * ((X.card-k).choose (p-k):ℝ) := by exact_mod_cast Nat.choose_mul hk
    have hs (U : Point n) (hU : U ∈ X.powersetCard p) :
        density D U = missing D U / p.choose k := by
      rw [density,(mem_powersetCard.mp hU).2]
    rw [sum_congr rfl hs,← sum_div,missing_sum D X hk,density]
    field_simp
    linear_combination -missing D X * heq
  · have he : X.powersetCard p = ∅ := by
      rw [← card_eq_zero,card_powersetCard,Nat.choose_eq_zero_of_lt (by omega)]
    rw [he,sum_empty,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]

end
end Typical.Blocks
