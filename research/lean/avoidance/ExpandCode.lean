import ExpandTail
import ExpandLengths

/-!
# Decode a paid remainder from the enlarged legal sample
-/
namespace Flagship.Containers.Routing.Expansion
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def pool (K : Graph V) (W P : Finset V) : Graph V :=
  W.powerset.filter fun X => Legal K (P ∪ X)

def window (K : Graph V) (W P : Finset V) (z : ℝ) : Graph V :=
  (pool K W P).filter fun X => (X.card:ℝ) ≤ z

def book (K H : Graph V) (W P Y : Finset V) (m : ℕ) :=
  (labels (blocked K W (P ∪ Y)) m).sigma fun T => (found H (Y ∪ T)).powerset

theorem paid (hq : 0 ≤ q) (ha : 256*q ≤ a)
    (hk : k ≤ 2*U.card) (hu : U ⊆ F) (hd : Disjoint X U) :
    a^X.card * q^F.card ≤ a^(X ∪ U).card * ((1/16:ℝ)^k * q^(F \ U).card) := by
  have ha' : 0 ≤ a := by linarith
  have ht : q^U.card ≤ a^U.card * (1/16:ℝ)^k := by
    calc
      _ ≤ (a*((1/16:ℝ)^2))^U.card := pow_le_pow_left₀ hq (by linarith) _
      _ ≤ _ := by
        rw [mul_pow,←pow_mul]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by positivity)
  have hf : F.card = U.card + (F \ U).card := by
    rw [card_sdiff_of_subset hu]; have := card_le_card hu;omega
  rw [hf,pow_add,card_union_of_disjoint hd,pow_add]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht
    (show 0 ≤ q^(F \ U).card by positivity)) (show 0 ≤ a^X.card by positivity)).trans_eq (by ring)

theorem mail (hq : 0 ≤ q) (ha : 256*q ≤ a) (hk : k ≤ 2*s)
    (hr : ranked H W k) (hg : Guards K P H)
    (he : X ∈ window K W P z) (hf : F ∈ remain H (early K H W (P ∪ X) s) X) :
    ∃ Y ∈ window K W P (z+k), ∃ T,
      (⟨T,F⟩ : (_ : Finset V) × Finset V) ∈ book K H W P Y (k-s) ∧
      Y \ F = X ∧ a^X.card * q^F.card ≤ a^Y.card * ((1/16:ℝ)^k * q^T.card) := by
  obtain ⟨hi,hl⟩ := mem_filter.mp he
  obtain ⟨hw,hx⟩ := mem_filter.mp hi
  have h := (mem_filter.mp hf).1
  obtain ⟨hW,hk'⟩ := active_size hr h
  obtain ⟨U,hus,hn,hy,hu,hg'⟩ := maximal hr hg hx hf
  have he' : X ∪ U ∪ (F \ U) = X ∪ F := by rw [union_assoc,union_sdiff_of_subset hus]
  have hu₁ := card_sdiff_of_subset hus
  refine ⟨X ∪ U,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset (mem_powerset.mp hw) (hus.trans hW)),hy⟩,?_⟩,
    F \ U,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hg',hu,by dsimp;omega⟩,?_⟩,?_,
      paid hq ha (by omega) hus (disjoint_of_subset_right hus (apart h))⟩
  · have hu' : (X ∪ U).card ≤ X.card+k := (card_union_le _ _).trans
      (Nat.add_le_add_left ((card_le_card hus).trans hk') _)
    exact (Nat.cast_le (α:=ℝ) |>.mpr hu').trans (by rw [Nat.cast_add];linarith)
  · rw [he']; exact mem_powerset.mpr (finds (hg _ hx) h)
  · rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (apart h),
      sdiff_eq_empty_iff_subset.mpr hus,union_empty]

theorem dispatch (hq : 0 ≤ q) (ha : 256*q ≤ a) (hk : k ≤ 2*s)
    (hr : ranked H W k) (hg : Guards K P H) (z : ℝ) :
    ∑ X ∈ window K W P z, a^X.card * bill q (remain H (early K H W (P ∪ X) s) X) ≤
    ∑ Y ∈ window K W P (z+k), ∑ u ∈ book K H W P Y (k-s),
      a^Y.card * ((1/16:ℝ)^k * q^u.1.card) := by
  have ha' : 0 ≤ a := by linarith
  simp only [bill_sum,mul_sum]
  rw [sum_sigma',sum_sigma']
  apply pay_by_decoding _ _ _ _ (fun z => ⟨z.1 \ z.2.2,z.2.2⟩)
  · exact fun z _ => by positivity
  intro z hz
  obtain ⟨X,F⟩ := z
  obtain ⟨hh,hf⟩ := mem_sigma.mp hz
  obtain ⟨Y,hy,T,hu,he,hc⟩ := mail hq ha hk hr hg hh hf
  refine ⟨⟨Y,T,F⟩,mem_sigma.mpr ⟨hy,hu⟩,?_,hc⟩
  change (⟨Y \ F,F⟩ : (_ : Finset V) × Finset V) = ⟨X,F⟩
  rw [he]

end
end Flagship.Containers.Routing.Expansion
