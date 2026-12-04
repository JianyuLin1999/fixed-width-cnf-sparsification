import LocalBarrier

/-! Uniform layers of a hereditary family. Splitting an (l+3)-set into
an l-set and a triple gives an exact double count on the ambient layer and
an injection for the hereditary subfamily. -/
namespace Phase9.BandCount
open Finset LocalBarrier
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def allowed (K : Finset (Finset V)) (l : ℕ) :=
  (level l).filter (avoids K)

theorem split_count (K : Finset (Finset V)) (l : ℕ) :
    (allowed K (l+3)).card*(l+3).choose l ≤ (allowed K l).card*(allowed K 3).card := by
  classical
  let src := (allowed K (l+3)).sigma (fun Z => Z.powersetCard l)
  let dst := (allowed K l) ×ˢ (allowed K 3)
  let f (a : Sigma (fun _ : Finset V => Finset V)) := (a.2,a.1 \ a.2)
  have members {Z B : Finset V} (hw : (⟨Z,B⟩ : Sigma (fun _ : Finset V => Finset V))∈src) :
      Z.card=l+3 ∧ avoids K Z ∧ B ⊆ Z ∧ B.card=l := by
    obtain ⟨hZ,hB⟩ := mem_sigma.mp hw
    exact ⟨(mem_powersetCard.mp (mem_filter.mp hZ).1).2,(mem_filter.mp hZ).2,mem_powersetCard.mp hB⟩
  have map : Set.MapsTo f (↑src) (↑dst) := by
    rintro ⟨Z,B⟩ hw
    obtain ⟨size,safe,sub,num⟩ := members hw
    have down {A : Finset V} (h : A⊆Z) : avoids K A := fun P hp bad => safe P hp (bad.trans h)
    have dif : (Z \ B).card=3 := by rw [card_sdiff_of_subset sub,size,num]; omega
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
  have size_eq : src.card=(allowed K (l+3)).card*(l+3).choose l := by
    rw [show src.card=∑ Z∈allowed K (l+3), (Z.powersetCard l).card from card_sigma ..]
    calc
      _ = ∑ _Z∈allowed K (l+3),(l+3).choose l := sum_congr rfl fun Z hz => by
        rw [card_powersetCard,(mem_powersetCard.mp (mem_filter.mp hz).1).2]
      _ = _ := by simp
  exact size_eq ▸ ((card_le_card_of_injOn f map inj).trans_eq (card_product ..))

theorem band (K : Finset (Finset V)) (k : ℕ) {ρ : ℝ} (hn : 0≤ρ)
    (ratio : ∀ j<k, ((allowed K 3).card:ℝ) ≤ ρ*((Fintype.card V-3*j).choose 3:ℕ))
    (room : 3*k ≤ Fintype.card V) :
    ((allowed K (3*k)).card:ℝ) ≤ ρ^k * ((Fintype.card V).choose (3*k):ℕ) := by
  classical
  induction k with
  | zero =>
    simpa [allowed,level] using
      (show ((filter (avoids K) ((univ : Finset V).powersetCard 0)).card:ℝ) ≤ 1 by
        exact_mod_cast (card_filter_le ..).trans_eq (by simp))
  | succ k ih =>
    have lim : 3*k≤Fintype.card V := by omega
    have prev := ih (fun j hj=>ratio j (by omega)) lim
    have triple := ratio k (by omega)
    let h := Fintype.card V
    let l := 3*k
    have split : ((allowed K (l+3)).card:ℝ)*(l+3).choose l ≤
        ((allowed K l).card:ℝ)*(allowed K 3).card := by exact_mod_cast split_count K l
    have id : (h.choose (l+3):ℝ)*(l+3).choose l=(h.choose l:ℝ)*(h-l).choose 3 := by
      exact_mod_cast (show h.choose (l+3)*(l+3).choose l=h.choose l*(h-l).choose 3 by
        simpa using (Nat.choose_mul (n:=h) (k:=l+3) (s:=l) (by omega)))
    have pos : (0:ℝ)<(l+3).choose l := by exact_mod_cast (Nat.choose_pos (by omega : l≤l+3))
    change ((allowed K (l+3)).card:ℝ) ≤ ρ^(k+1)*(h.choose (l+3):ℕ)
    apply (le_of_mul_le_mul_right ?_ pos)
    calc
      _ ≤ _ := split
      _ ≤ (ρ^k * (h.choose l:ℕ))*(ρ*((h-l).choose 3:ℕ)) := mul_le_mul prev triple (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; nlinarith only [congrArg (fun x : ℝ => ρ^k*ρ*x) id]

/-- Choose-three counts vary slowly when vertices are removed. -/
theorem triple_delete (h l : ℕ) :
    h.choose 3 ≤ (h-l).choose 3 + l*h.choose 2 := by
  induction l with
  | zero => simp
  | succ l ih =>
    by_cases cond : l<h
    · have eq : h-l=(h-(l+1))+1 := by omega
      have inc : (h-(l+1)).choose 2≤h.choose 2 := Nat.choose_le_choose _ (by omega)
      have hh : (h-l).choose 3=(h-(l+1)).choose 2+(h-(l+1)).choose 3 := by rw [eq]; exact Nat.choose_succ_succ _ _
      rw [hh] at ih
      rw [Nat.succ_mul]; omega
    · have z : h-l=0 := by omega
      have y : h-(l+1)=0 := by omega
      rw [z] at ih
      rw [y,Nat.succ_mul]; omega

theorem band_sparse (K : Finset (Finset V)) (k : ℕ)
    (missing : 24*(allowed K 3).card ≤ 23*(Fintype.card V).choose 3)
    (enough : 1000*(3*k)+2 ≤ Fintype.card V) :
    ((allowed K (3*k)).card:ℝ) ≤ (47/48:ℝ)^k*((Fintype.card V).choose (3*k):ℕ) := by
  let h := Fintype.card V
  apply band K k (by norm_num) _ (by omega)
  intro j hj
  have dec := triple_delete h (3*j)
  have rel : 3*h.choose 3 = h.choose 2*(h-2) := by
    simpa only [Nat.reduceAdd,Nat.mul_comm 3] using Nat.choose_succ_right_eq h 2
  change 24*(allowed K 3).card≤23*h.choose 3 at missing
  have big : 48*(allowed K 3).card ≤ 47*(h-3*j).choose 3 := by
    have stronger : 150*(3*j)≤h-2 := by dsimp [h]; omega
    have strong := Nat.mul_le_mul_left (h.choose 2) stronger
    nlinarith only [rel,missing,dec,strong]
  exact_mod_cast (show ((allowed K 3).card:ℝ)≤47/48*((h-3*j).choose 3:ℕ) by
    have : 48*((allowed K 3).card:ℝ) ≤ 47*(((h-3*j).choose 3:ℕ):ℝ) := by exact_mod_cast big
    linarith)
end Phase9.BandCount
