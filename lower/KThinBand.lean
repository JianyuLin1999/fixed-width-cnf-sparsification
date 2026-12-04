import BandCount

/-! Avoiding a family of keys on a uniform layer, with arbitrary block width. -/
namespace FixedWidthKernel.Thin
open Finset Phase9.LocalBarrier Phase9.BandCount
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem split_count (K : Finset (Finset V)) (w l : ℕ) :
    (allowed K (l+w)).card*(l+w).choose l ≤ (allowed K l).card*(allowed K w).card := by
  classical
  let src := (allowed K (l+w)).sigma (fun Z => Z.powersetCard l)
  let dst := (allowed K l) ×ˢ (allowed K w)
  let f (a : Sigma (fun _ : Finset V => Finset V)) := (a.2,a.1 \ a.2)
  have members {Z B : Finset V} (hw : (⟨Z,B⟩ : Sigma (fun _ : Finset V => Finset V))∈src) :
      Z.card=l+w ∧ avoids K Z ∧ B ⊆ Z ∧ B.card=l := by
    obtain ⟨hZ,hB⟩ := mem_sigma.mp hw
    exact ⟨(mem_powersetCard.mp (mem_filter.mp hZ).1).2,(mem_filter.mp hZ).2,mem_powersetCard.mp hB⟩
  have map : Set.MapsTo f (↑src) (↑dst) := by
    rintro ⟨Z,B⟩ hw
    obtain ⟨size,safe,sub,num⟩ := members hw
    have down {A : Finset V} (h : A⊆Z) : avoids K A := fun P hp bad => safe P hp (bad.trans h)
    have dif : (Z \ B).card=w := by rw [card_sdiff_of_subset sub,size,num]; omega
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,num⟩,down sub⟩,
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,dif⟩,down sdiff_subset⟩⟩
  have inj : Set.InjOn f ↑src := by
    rintro ⟨Z,B⟩ h1 ⟨W,U⟩ h2 eq
    obtain ⟨b,d⟩ := Prod.mk.inj eq
    change B=U at b
    subst U
    have zz : Z=W := (union_sdiff_of_subset (members h1).2.2.1).symm.trans
       ((congrArg (fun T : Finset V => B∪T) d).trans (union_sdiff_of_subset (members h2).2.2.1))
    subst W
    rfl
  have size_eq : src.card=(allowed K (l+w)).card*(l+w).choose l := by
    rw [show src.card=∑ Z∈allowed K (l+w), (Z.powersetCard l).card from card_sigma ..]
    calc
      _ = ∑ _Z∈allowed K (l+w),(l+w).choose l := sum_congr rfl fun Z hz => by
        rw [card_powersetCard,(mem_powersetCard.mp (mem_filter.mp hz).1).2]
      _ = _ := by simp
  exact size_eq ▸ ((card_le_card_of_injOn f map inj).trans_eq (card_product ..))

theorem band (K : Finset (Finset V)) (w k : ℕ) {ρ : ℝ} (hn : 0≤ρ)
    (ratio : ∀ j<k, ((allowed K w).card:ℝ) ≤ ρ*((Fintype.card V-w*j).choose w:ℕ))
    (room : w*k ≤ Fintype.card V) :
    ((allowed K (w*k)).card:ℝ) ≤ ρ^k * ((Fintype.card V).choose (w*k):ℕ) := by
  classical
  induction k with
  | zero =>
    simpa [allowed,level] using
      (show ((filter (avoids K) ((univ : Finset V).powersetCard 0)).card:ℝ) ≤ 1 by
        exact_mod_cast (card_filter_le ..).trans_eq (by simp))
  | succ k ih =>
    have lim : w*k≤Fintype.card V := by rw [Nat.mul_succ] at room; omega
    have prev := ih (fun j hj=>ratio j (by omega)) lim
    have triple := ratio k (by omega)
    let h := Fintype.card V
    let l := w*k
    have split : ((allowed K (l+w)).card:ℝ)*(l+w).choose l ≤
        ((allowed K l).card:ℝ)*(allowed K w).card := by exact_mod_cast split_count K w l
    have id : (h.choose (l+w):ℝ)*(l+w).choose l=(h.choose l:ℝ)*(h-l).choose w := by
      exact_mod_cast (show h.choose (l+w)*(l+w).choose l=h.choose l*(h-l).choose w by
        simpa using (Nat.choose_mul (n:=h) (k:=l+w) (s:=l) (by omega)))
    have pos : (0:ℝ)<(l+w).choose l := by exact_mod_cast (Nat.choose_pos (by omega : l≤l+w))
    rw [Nat.mul_succ]
    change ((allowed K (l+w)).card:ℝ) ≤ ρ^(k+1)*(h.choose (l+w):ℕ)
    apply (le_of_mul_le_mul_right ?_ pos)
    calc
      _ ≤ _ := split
      _ ≤ (ρ^k * (h.choose l:ℕ))*(ρ*((h-l).choose w:ℕ)) := mul_le_mul prev triple (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; nlinarith only [congrArg (fun x : ℝ => ρ^k*ρ*x) id]

/-- Removing l vertices destroys at most l times the number of possible
choices of the other w vertices in a (w+1)-set. -/
theorem choose_delete (h l w : ℕ) :
    h.choose (w+1) ≤ (h-l).choose (w+1) + l*h.choose w := by
  induction l with
  | zero => simp
  | succ l ih =>
    by_cases cond : l<h
    · have eq : h-l=(h-(l+1))+1 := by omega
      have inc : (h-(l+1)).choose w≤h.choose w := Nat.choose_le_choose _ (by omega)
      have hh : (h-l).choose (w+1)=(h-(l+1)).choose w+(h-(l+1)).choose (w+1) := by
        rw [eq]; exact Nat.choose_succ_succ _ _
      rw [hh] at ih
      rw [Nat.succ_mul]; omega
    · have z : h-l=0 := by omega
      have y : h-(l+1)=0 := by omega
      rw [z] at ih
      rw [y,Nat.succ_mul]; omega

/-- Threshold 1/(d+1) yields per-draw escape at most (2d+1)/(2d+2),
provided the whole layer removes a sufficiently small fraction of vertices. -/
theorem band_sparse (K : Finset (Finset V)) (w u d : ℕ)
    (missing : (d+1)*(allowed K (w+1)).card ≤ d*(Fintype.card V).choose (w+1))
    (enough : (2*d+1)*((w+1)*u)*(w+1)+w ≤ Fintype.card V) :
    ((allowed K ((w+1)*u)).card:ℝ) ≤ ((2*(d:ℝ)+1)/(2*d+2))^u*
      ((Fintype.card V).choose ((w+1)*u):ℕ) := by
  let h := Fintype.card V
  have uh : (w+1)*u ≤ h := by
    apply le_trans _ ((Nat.le_add_right _ _).trans enough)
    calc
      _ ≤ (2*d+1)*((w+1)*u) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  apply band K (w+1) u (by positivity) _ uh
  intro j hj
  let l := (w+1)*j
  have dl : (2*d+1)*l*(w+1) ≤ h-w := by
    have lg : l ≤ (w+1)*u := Nat.mul_le_mul_left _ hj.le
    have z := Nat.mul_le_mul_right (w+1) (Nat.mul_le_mul_left (2*d+1) lg)
    dsimp [h] at *
    omega
  have rel := Nat.choose_succ_right_eq h w
  have loss : (2*d+1)*(l*h.choose w) ≤ h.choose (w+1) := by
    apply Nat.le_of_mul_le_mul_right (c:=(w+1)) (by
      calc
        (2*d+1)*(l*h.choose w)*(w+1) = h.choose w*((2*d+1)*l*(w+1)) := by ring
        _ ≤ h.choose w*(h-w) := Nat.mul_le_mul_left _ dl
        _ = _ := rel.symm) (by omega)
  have dec := choose_delete h l w
  have m := Nat.mul_le_mul_left 2 missing
  have dd := Nat.mul_le_mul_left (2*d+1) dec
  change (d+1)*(allowed K (w+1)).card ≤ d*h.choose (w+1) at missing
  change 2*((d+1)*(allowed K (w+1)).card) ≤ 2*(d*h.choose (w+1)) at m
  have b : (2*d+2)*(allowed K (w+1)).card ≤ (2*d+1)*(h-l).choose (w+1) := by
    nlinarith only [m, loss, dd]
  have cast : (2*(d:ℝ)+2)*((allowed K (w+1)).card:ℝ) ≤
      (2*(d:ℝ)+1)*(((h-l).choose (w+1):ℕ):ℝ) := by exact_mod_cast b
  change _ ≤ _ * (((h-l).choose (w+1):ℕ):ℝ)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [cast]
end FixedWidthKernel.Thin
