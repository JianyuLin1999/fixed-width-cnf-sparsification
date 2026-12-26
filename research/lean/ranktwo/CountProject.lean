import RepairProject
import RepairDifference

/-!
# Restricting edit layouts by vertex mass

The sum of a block's imbalance and its vertex mass increases with
each side mass. This gives a projection bound independent of degrees.
For isolated deletions the edge projection loses nothing.
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V}
variable {W U X Y A B : Finset V} {w : V → ℝ}
variable {a b x y e : ℝ}

theorem skew_trim_left (hb : 0 ≤ b) (hx : x ≤ a) :
    skew x b + x ≤ skew a b + a := by
  have h := abs_add_le (1-a) (a-x)
  rw [abs_of_nonneg (sub_nonneg.mpr hx),show 1-a+(a-x) = 1-x by ring] at h
  unfold skew
  linarith only [mul_le_mul_of_nonneg_left h hb,
    mul_le_mul_of_nonneg_left (neg_le_abs (1-b)) (sub_nonneg.mpr hx)]

theorem skew_trim (ha : 0 ≤ a) (hy : 0 ≤ y) (hx : x ≤ a) (hb : y ≤ b) :
    skew x y + (x+y) ≤ skew a b + (a+b) := by
  have h := skew_trim_left ha hb
  rw [skew_symm y a,skew_symm b a] at h
  linarith only [skew_trim_left hy hx,h]

theorem offer_trim (hw : ∀ i, 0 < w i) (H : Graph V)
    (hd : Disjoint A B) (hx : X ⊆ A) (hy : Y ⊆ B) :
    offer H w X Y + vol w (X ∪ Y) ≤ offer H w A B + vol w (A ∪ B) := by
  rw [vol_add (hd.mono hx hy),vol_add hd]
  have hh := holes_mono hw H hx hy
  unfold holes at hh
  unfold offer
  linarith only [hh,links_mono hw H hx hx,links_mono hw H hy hy,
    skew_trim (vol_nn hw A) (vol_nn hw Y) (vol_mono hw hx) (vol_mono hw hy)]

theorem Layout.trim (p : Layout H w W e) (hw : ∀ i, 0 < w i) (U : Finset V) :
    ∃ c, Layout H w (W ∩ U) c ∧ c + vol w (W ∩ U) ≤ e + vol w W := by
  induction p with
  | clear A hf =>
    have hs : A ∩ U ⊆ A := inter_subset_left
    exact ⟨_, .clear _ (hf.sub hs),add_le_add (links_mono hw _ hs hs) (vol_mono hw hs)⟩
  | block A B hd hf =>
    rw [union_inter_distrib_right]
    have ha : A ∩ U ⊆ A := inter_subset_left
    have hb : B ∩ U ⊆ B := inter_subset_left
    exact ⟨_, .block _ _ (hd.mono ha hb) (hf.sub (union_subset_union ha hb)),
      offer_trim hw H hd ha hb⟩
  | @join A B a b hd _ _ ia ib =>
    rw [union_inter_distrib_right]
    have ha : A ∩ U ⊆ A := inter_subset_left
    have hb : B ∩ U ⊆ B := inter_subset_left
    obtain ⟨c,pc,hc⟩ := ia
    obtain ⟨d,pd,hd'⟩ := ib
    refine ⟨_, .join (hd.mono ha hb) pc pd, ?_⟩
    rw [vol_add (hd.mono ha hb),vol_add hd]
    linarith only [hc,hd',links_mono hw H ha hb]
  | @erase A B b hd _ ib =>
    rw [union_inter_distrib_right]
    have ha : A ∩ U ⊆ A := inter_subset_left
    have hb : B ∩ U ⊆ B := inter_subset_left
    obtain ⟨d,pd,hd'⟩ := ib
    refine ⟨_, .erase _ (hd.mono ha hb) pd, ?_⟩
    rw [vol_add (hd.mono ha hb),vol_add hd]
    linarith only [hd',vol_mono hw ha]

theorem rho_trim (hw : ∀ i, 0 < w i) (H : Graph V) (hs : Y ⊆ U) :
    rho H w Y ≤ rho H w U + vol w (U \ Y) := by
  rw [←sub_le_iff_le_add]
  refine rho_ge fun _ p => ?_
  obtain ⟨c,hc,h⟩ := p.trim hw Y
  rw [inter_eq_right.mpr hs] at hc h
  linarith only [hc.bound hw,h,vol_sub hs w]

theorem rho_unisolated (hw : ∀ i, 0 < w i) (H : Graph V) (hs : Y ⊆ U)
    (hiso : ∀ i ∈ U \ Y, ∀ j ∈ U, ({i,j} : Finset V) ∉ H) :
    rho H w Y ≤ rho H w U := by
  have he := links_vanish w hiso
  have hy := links_vanish (A:=U \ Y) (B:=Y) (H:=H) w
    (fun i hi j hj => hiso i hi j (hs hj))
  have h := rho_restrict hw H hs
  rw [←links_sub hs H w U,he,zero_add,links_symm H w Y U,
    ←links_sub hs H w Y,hy,zero_add] at h
  exact le_of_add_le_add_right h

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
