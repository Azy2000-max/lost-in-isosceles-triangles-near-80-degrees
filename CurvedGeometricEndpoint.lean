module
public import Mathlib
public import Mathlib.Util.AssertNoSorry
public import Lean.Util.CollectAxioms

@[expose] public section
noncomputable section

section


namespace CurvedProof

abbrev Point := ℝ × ℝ
abbrev Time := Set.Icc (0 : ℝ) 1
abbrev Curve := ContinuousMap Time Point

def zeroTime : Time := ⟨0, by constructor <;> norm_num⟩

def dot (u x : Point) : ℝ := u.1 * x.1 + u.2 * x.2

def euclideanNorm (x : Point) : ℝ := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)

def euclideanDist (x y : Point) : ℝ := euclideanNorm (x - y)

theorem euclideanNorm_nonneg (x : Point) : 0 ≤ euclideanNorm x :=
  Real.sqrt_nonneg _

@[simp] theorem euclideanDist_self (x : Point) : euclideanDist x x = 0 := by
  simp [euclideanDist, euclideanNorm]

def rotate (θ : ℝ) (x : Point) : Point :=
  (Real.cos θ * x.1 - Real.sin θ * x.2,
   Real.sin θ * x.1 + Real.cos θ * x.2)

def direction (θ : ℝ) : Point := (Real.cos θ, Real.sin θ)

def placement (θ : ℝ) (t x : Point) : Point := rotate θ x + t

def dilate (a : ℝ) (K : Set Point) : Set Point := (fun x => a • x) '' K

theorem dot_rotate (θ : ℝ) (u x : Point) :
    dot u (rotate θ x) = dot (rotate (-θ) u) x := by
  simp only [dot, rotate, Real.cos_neg, Real.sin_neg]
  ring

theorem dot_add (u x y : Point) : dot u (x + y) = dot u x + dot u y := by
  change u.1 * (x.1 + y.1) + u.2 * (x.2 + y.2) =
    (u.1 * x.1 + u.2 * x.2) + (u.1 * y.1 + u.2 * y.2)
  ring

structure Subdivision where
  n : ℕ
  time : Fin (n + 1) → Time
  ordered : Monotone time

def zeroSubdivision : Subdivision where
  n := 0
  time := fun _ => zeroTime
  ordered := by intro i j hij; exact le_rfl

def chordSum (γ : Curve) (p : Subdivision) : ℝ :=
  ∑ i : Fin p.n, euclideanDist (γ (p.time i.succ)) (γ (p.time i.castSucc))

def chordSums (γ : Curve) : Set ℝ := Set.range (chordSum γ)

def Rectifiable (γ : Curve) : Prop := BddAbove (chordSums γ)

structure Path where
  curve : Curve
  rectifiable : Rectifiable curve

def Path.trace (γ : Path) : Set Point := Set.range γ.curve

def Path.length (γ : Path) : ℝ := sSup (chordSums γ.curve)

theorem zero_mem_chordSums (γ : Curve) : 0 ∈ chordSums γ := by
  refine ⟨zeroSubdivision, ?_⟩
  change (∑ _i : Fin 0, euclideanDist (γ zeroTime) (γ zeroTime)) = 0
  simp only [euclideanDist_self, Finset.sum_const_zero]

theorem Path.length_nonneg (γ : Path) : 0 ≤ γ.length := by
  exact le_csSup γ.rectifiable (zero_mem_chordSums γ.curve)

theorem Path.chordSum_le_length (γ : Path) (p : Subdivision) :
    chordSum γ.curve p ≤ γ.length :=
  le_csSup γ.rectifiable ⟨p, rfl⟩

theorem Path.trace_nonempty (γ : Path) : γ.trace.Nonempty :=
  ⟨γ.curve zeroTime, ⟨zeroTime, rfl⟩⟩

theorem Path.trace_compact (γ : Path) : IsCompact γ.trace := by
  exact isCompact_range γ.curve.continuous

def forest (α : ℝ) : Set Point :=
  convexHull ℝ
    ({(-Real.cos α, 0), (Real.cos α, 0), (0, Real.sin α)} : Set Point)

def FitsClosed (α θ : ℝ) (t : Point) (K : Set Point) : Prop :=
  placement θ t '' K ⊆ forest α

def FitsInterior (α θ : ℝ) (t : Point) (K : Set Point) : Prop :=
  placement θ t '' K ⊆ interior (forest α)

def Escapes (α : ℝ) (γ : Path) : Prop :=
  ∀ θ : ℝ, ∀ t : Point, ¬ FitsInterior α θ t γ.trace

def escapeSpectrum (α : ℝ) : Set ℝ :=
  {L | ∃ γ : Path, Escapes α γ ∧ γ.length = L}

def escapeLength (α : ℝ) : ℝ := sInf (escapeSpectrum α)

def EscapesOneTurn (α : ℝ) (γ : Path) : Prop :=
  ∀ θ ∈ Set.Ico (0 : ℝ) (2*Real.pi), ∀ t : Point,
    ¬ FitsInterior α θ t γ.trace

def escapeSpectrumOneTurn (α : ℝ) : Set ℝ :=
  {L | ∃ γ : Path, EscapesOneTurn α γ ∧ γ.length = L}

def escapeLengthOneTurn (α : ℝ) : ℝ := sInf (escapeSpectrumOneTurn α)

theorem rotation_one_turn (θ : ℝ) :
    ∃ φ ∈ Set.Ico (0 : ℝ) (2*Real.pi), ∀ x : Point, rotate φ x = rotate θ x := by
  let k : ℤ := Int.floor (θ / (2 * Real.pi))
  let φ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hp : 0 < 2 * Real.pi := by positivity
  have hklo : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
  have hkhi : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ hp).mp hklo
  have hhi : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hp).mp hkhi
  have harg : φ + (k : ℝ) * (2 * Real.pi) = θ := by
    dsimp [φ]
    ring
  have hs : Real.sin φ = Real.sin θ := by
    calc
      Real.sin φ = Real.sin (φ + (k : ℝ) * (2 * Real.pi)) :=
        (Real.sin_add_int_mul_two_pi φ k).symm
      _ = Real.sin θ := congrArg Real.sin harg
  have hc : Real.cos φ = Real.cos θ := by
    calc
      Real.cos φ = Real.cos (φ + (k : ℝ) * (2 * Real.pi)) :=
        (Real.cos_add_int_mul_two_pi φ k).symm
      _ = Real.cos θ := congrArg Real.cos harg
  refine ⟨φ, ⟨?_, ?_⟩, ?_⟩
  · dsimp [φ]
    linarith
  · dsimp [φ]
    nlinarith
  · intro x
    simp only [rotate, hs, hc]

theorem escapes_one_turn_iff (α : ℝ) (γ : Path) :
    EscapesOneTurn α γ ↔ Escapes α γ := by
  constructor
  · intro h θ t ht
    obtain ⟨φ, hφ, hr⟩ := rotation_one_turn θ
    have hp : placement φ t = placement θ t := by
      funext x
      simp only [placement, hr x]
    apply h φ hφ t
    unfold FitsInterior
    rw [hp]
    exact ht
  · intro h θ hθ t
    exact h θ t

theorem escapeLength_one_turn_eq (α : ℝ) :
    escapeLengthOneTurn α = escapeLength α := by
  have hs : escapeSpectrumOneTurn α = escapeSpectrum α := by
    ext L
    constructor
    · rintro ⟨γ, hγ, hlen⟩
      exact ⟨γ, (escapes_one_turn_iff α γ).mp hγ, hlen⟩
    · rintro ⟨γ, hγ, hlen⟩
      exact ⟨γ, (escapes_one_turn_iff α γ).mpr hγ, hlen⟩
  unfold escapeLengthOneTurn escapeLength
  rw [hs]

theorem least_escape_from_upper_and_lower
    (α L : ℝ) (candidate : Path)
    (hlen : candidate.length = L) (hescape : Escapes α candidate)
    (hfit : ∀ γ : Path, γ.length < L →
      ∃ θ t, FitsInterior α θ t γ.trace) :
    IsLeast (escapeSpectrum α) L := by
  constructor
  · exact ⟨candidate, hescape, hlen⟩
  · intro r hr
    rcases hr with ⟨γ, hγ, hlenγ⟩
    by_contra h
    have hlt : γ.length < L := by
      rw [hlenγ]
      exact lt_of_not_ge h
    obtain ⟨θ, t, ht⟩ := hfit γ hlt
    exact hγ θ t ht

theorem escapeLength_eq_of_isLeast {α L : ℝ}
    (h : IsLeast (escapeSpectrum α) L) :
    escapeLength α = L := by
  exact le_antisymm
    (csInf_le ⟨L, h.2⟩ h.1)
    (le_csInf ⟨L, h.1⟩ h.2)

def nPlus (α : ℝ) : Point := (Real.sin α, Real.cos α)
def nMinus (α : ℝ) : Point := (-Real.sin α, Real.cos α)
def nZero : Point := (0, -1)

def support (K : Set Point) (u : Point) : ℝ :=
  sSup ((fun x => dot u x) '' K)

def gauge (α : ℝ) (K : Set Point) (θ : ℝ) : ℝ :=
  support K (rotate (-θ) (nPlus α)) +
  support K (rotate (-θ) (nMinus α)) +
  2 * Real.cos α * support K (rotate (-θ) nZero)

theorem sin_cos_pos {α : ℝ} (hα : 0 < α ∧ α < Real.pi / 2) :
    0 < Real.sin α ∧ 0 < Real.cos α := by
  constructor
  · exact Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos])
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα.2⟩

theorem translation_closed_algebra (s c Hp Hm H0 : ℝ)
    (hs : 0 < s) (hc : 0 < c) :
    (∃ x y : ℝ, H0 ≤ y ∧
      s * x + c * y ≤ s * c - Hp ∧
      -(s * x) + c * y ≤ s * c - Hm) ↔
      Hp + Hm + 2 * c * H0 ≤ 2 * s * c := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hx : s * ((Hm - Hp) / (2 * s)) = (Hm - Hp) / 2 := by
    field_simp [hs0]
  constructor
  · rintro ⟨x, y, hy, hp, hm⟩
    have hcy := mul_nonneg (le_of_lt hc) (sub_nonneg.mpr hy)
    nlinarith
  · intro h
    refine ⟨(Hm - Hp) / (2 * s), H0, le_rfl, ?_, ?_⟩
    · rw [hx]
      linarith
    · rw [hx]
      linarith

theorem translation_interior_algebra (s c Hp Hm H0 : ℝ)
    (hs : 0 < s) (hc : 0 < c) :
    (∃ x y : ℝ, H0 < y ∧
      s * x + c * y < s * c - Hp ∧
      -(s * x) + c * y < s * c - Hm) ↔
      Hp + Hm + 2 * c * H0 < 2 * s * c := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hx : s * ((Hm - Hp) / (2 * s)) = (Hm - Hp) / 2 := by
    field_simp [hs0]
  constructor
  · rintro ⟨x, y, hy, hp, hm⟩
    have hcy := mul_pos hc (sub_pos.mpr hy)
    nlinarith
  · intro h
    let g := 2 * s * c - (Hp + Hm + 2 * c * H0)
    have hg : 0 < g := by dsimp [g]; linarith
    let y := H0 + g / (4 * c)
    have hy : H0 < y := by
      have hd := div_pos hg (show 0 < 4 * c by positivity)
      dsimp [y]
      linarith
    have hcy : c * y = c * H0 + g / 4 := by
      dsimp [y]
      field_simp [hc0]
    refine ⟨(Hm - Hp) / (2 * s), y, hy, ?_, ?_⟩
    · rw [hx, hcy]
      dsimp [g] at *
      linarith
    · rw [hx, hcy]
      dsimp [g] at *
      linarith

structure Polygon where
  n : ℕ
  vertex : Fin (n + 1) → Point

def Polygon.vertices (p : Polygon) : Set Point := Set.range p.vertex

def Polygon.length (p : Polygon) : ℝ :=
  ∑ i : Fin p.n, euclideanDist (p.vertex i.succ) (p.vertex i.castSucc)

theorem Polygon.length_nonneg (p : Polygon) : 0 ≤ p.length := by
  exact Finset.sum_nonneg (fun _ _ => euclideanNorm_nonneg _)

def Polygon.collinear (p : Polygon) : Prop :=
  ∃ a b : Point, ∀ i, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
    p.vertex i = (1 - r) • a + r • b

def Polygon.permute (p : Polygon) (σ : Equiv.Perm (Fin (p.n + 1))) : Polygon :=
  ⟨p.n, p.vertex ∘ σ⟩

def IsShortestVertexVisit (p : Polygon) : Prop :=
  Function.Injective p.vertex ∧
  (∀ i, p.vertex i ∉ convexHull ℝ (p.vertex '' {j | j ≠ i})) ∧
  (∀ σ : Equiv.Perm (Fin (p.n + 1)), p.length ≤ (p.permute σ).length)

def SupportsAt (p : Polygon) (i : Fin (p.n + 1)) (φ : ℝ) : Prop :=
  ∀ j, dot (direction φ) (p.vertex j) ≤ dot (direction φ) (p.vertex i)

inductive Contact where
  | p | a | bl | top | br | d | q
  deriving DecidableEq

structure SevenContacts (α : ℝ) (p : Polygon) where
  index : Contact → Fin (p.n + 1)
  baseWidth : ℝ
  width_pos : 0 < baseWidth
  left_base : p.vertex (index .p) = (0, 0)
  right_base : p.vertex (index .q) = (baseWidth, 0)
  above_base : ∀ i, 0 ≤ (p.vertex i).2
  support_a : SupportsAt p (index .a) (Real.pi / 2 + α)
  support_bl : SupportsAt p (index .bl) (3 * Real.pi / 2 - 2 * α)
  support_top : SupportsAt p (index .top) (Real.pi / 2)
  support_br : SupportsAt p (index .br) (2 * α - Real.pi / 2)
  support_d : SupportsAt p (index .d) (Real.pi / 2 - α)
  left_before :
    index .p ≤ index .top ∧ index .a ≤ index .top ∧ index .bl ≤ index .top
  right_after :
    index .top ≤ index .br ∧ index .top ≤ index .d ∧ index .top ≤ index .q

def SevenContacts.grouped {α : ℝ} {p : Polygon} (h : SevenContacts α p) : Prop :=
  max (h.index .p) (h.index .a) ≤ h.index .bl ∧
  h.index .br ≤ min (h.index .d) (h.index .q)

structure SweepFrame (α : ℝ) (p : Polygon) extends SevenContacts α p where
  shortest : IsShortestVertexVisit p
  left_semicircle : ∀ φ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2),
    ∃ i, i ≤ index .top ∧ SupportsAt p i φ
  right_semicircle : ∀ φ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
    ∃ i, index .top ≤ i ∧ SupportsAt p i φ


end CurvedProof
end

section


namespace CurvedProof
open Set

def projection (u : Point) : Point →L[ℝ] ℝ :=
  u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem projection_apply (u x : Point) : projection u x = dot u x := rfl

private def half (u : Point) (r : ℝ) : Set Point := (projection u) ⁻¹' Iic r

private theorem convex_half (u : Point) (r : ℝ) : Convex ℝ (half u r) :=
  convex_halfSpace_le (projection u).toLinearMap.isLinear _

private theorem interior_half {u : Point} (hu : u.2 ≠ 0) (r : ℝ) :
    interior (half u r) = (projection u) ⁻¹' Iio r := by
  have onto : Function.Surjective (projection u) := by
    intro z
    refine ⟨(0, z / u.2), ?_⟩
    simp [dot]
    field_simp
  rw [half, (projection u).interior_preimage onto, interior_Iic]

private theorem forest_halfplanes {α : ℝ} (hα : 0 < α ∧ α < Real.pi / 2) :
    forest α = half nZero 0 ∩ half (nPlus α) (Real.sin α * Real.cos α) ∩
      half (nMinus α) (Real.sin α * Real.cos α) := by
  obtain ⟨hs, hc⟩ := sin_cos_pos hα
  let s := Real.sin α
  let c := Real.cos α
  change 0 < s at hs
  change 0 < c at hc
  let A : Point := (-c, 0)
  let B : Point := (c, 0)
  let C : Point := (0, s)
  let G := convexHull ℝ ({A, B, C} : Set Point)
  change G = _
  apply Subset.antisymm
  · apply convexHull_min
    · intro x hx
      rcases hx with rfl | rfl | (rfl : x = C)
      all_goals
        simp only [Set.mem_inter_iff, half, Set.mem_preimage, Set.mem_Iic,
          projection_apply, dot, nZero, nPlus, nMinus, A, B, C]
        dsimp [s,c] at *
        constructor <;> try constructor
        all_goals nlinarith [mul_pos hs hc]
    · exact ((convex_half _ _).inter (convex_half _ _)).inter (convex_half _ _)
  · rintro ⟨x,y⟩ ⟨⟨h0,hp⟩,hm⟩
    change 0*x + (-1)*y ≤ 0 at h0
    change s*x + c*y ≤ s*c at hp
    change -s*x + c*y ≤ s*c at hm
    let pts : Fin 3 → Point := ![A,B,C]
    let weights : Fin 3 → ℝ := ![(s*c-s*x-c*y)/(2*s*c), (s*c+s*x-c*y)/(2*s*c), y/s]
    have hweights : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ weights i := by
      intro i _
      fin_cases i <;> dsimp [weights] <;> apply div_nonneg <;> first | positivity | linarith
    have hsum : ∑ i, weights i = 1 := by
      simp [Fin.sum_univ_three, weights]
      field_simp
      ring
    have hpts : ∀ i ∈ (Finset.univ : Finset (Fin 3)), pts i ∈ G := by
      intro i _
      apply subset_convexHull
      fin_cases i <;> simp [pts]
    have hmem := (convex_convexHull ℝ ({A,B,C} : Set Point)).sum_mem hweights hsum hpts
    have hvalue : ∑ i, weights i • pts i = (x,y) := by
      ext
      · simp [Fin.sum_univ_three, weights, pts, A, B, C]
        field_simp
        ring
      · simp [Fin.sum_univ_three, weights, pts, A, B, C]
        field_simp
    rwa [hvalue] at hmem

theorem mem_forest_iff {α : ℝ} (hα : 0 < α ∧ α < Real.pi / 2) (x : Point) :
    x ∈ forest α ↔ dot nZero x ≤ 0 ∧
      dot (nPlus α) x ≤ Real.sin α * Real.cos α ∧
      dot (nMinus α) x ≤ Real.sin α * Real.cos α := by
  rw [forest_halfplanes hα]
  exact and_assoc

theorem mem_interior_forest_iff {α : ℝ} (hα : 0 < α ∧ α < Real.pi / 2) (x : Point) :
    x ∈ interior (forest α) ↔ dot nZero x < 0 ∧
      dot (nPlus α) x < Real.sin α * Real.cos α ∧
      dot (nMinus α) x < Real.sin α * Real.cos α := by
  have hc := (sin_cos_pos hα).2.ne'
  rw [forest_halfplanes hα, interior_inter, interior_inter,
    interior_half (u := nZero) (by norm_num [nZero]),
    interior_half (u := nPlus α) hc, interior_half (u := nMinus α) hc]
  exact and_assoc

theorem support_attained {K : Set Point} (hne : K.Nonempty) (hK : IsCompact K) (u : Point) :
    ∃ x ∈ K, support K u = dot u x ∧ ∀ z ∈ K, dot u z ≤ dot u x :=
  hK.exists_sSup_image_eq_and_ge hne (projection u).continuous.continuousOn

theorem support_le_iff {K : Set Point} (hne : K.Nonempty) (hK : IsCompact K) (u : Point) (a : ℝ) :
    support K u ≤ a ↔ ∀ x ∈ K, dot u x ≤ a := by
  obtain ⟨x,hx,he,hm⟩ := support_attained hne hK u
  rw [he]
  exact ⟨fun h z hz => (hm z hz).trans h, fun h => h x hx⟩

theorem support_lt_iff {K : Set Point} (hne : K.Nonempty) (hK : IsCompact K) (u : Point) (a : ℝ) :
    support K u < a ↔ ∀ x ∈ K, dot u x < a := by
  obtain ⟨x,hx,he,hm⟩ := support_attained hne hK u
  rw [he]
  exact ⟨fun h z hz => (hm z hz).trans_lt h, fun h => h x hx⟩

private theorem dot_placement (θ : ℝ) (t u x : Point) :
    dot u (placement θ t x) = dot (rotate (-θ) u) x + dot u t := by
  rw [placement, dot_add, dot_rotate]

private theorem image_inside (f : Point → Point) (K B : Set Point) :
    f '' K ⊆ B ↔ ∀ x ∈ K, f x ∈ B :=
  ⟨fun h x hx => h ⟨x,hx,rfl⟩, fun h _ ⟨x,hx,he⟩ => he ▸ h x hx⟩

theorem closed_fit_iff {α : ℝ} (hα : 0 < α ∧ α < Real.pi/2)
    {K : Set Point} (hne : K.Nonempty) (hK : IsCompact K) (θ : ℝ) :
    (∃ t, FitsClosed α θ t K) ↔ gauge α K θ ≤ 2*Real.sin α*Real.cos α := by
  obtain ⟨hs,hc⟩ := sin_cos_pos hα
  rw [gauge, ← translation_closed_algebra _ _ _ _ _ hs hc]
  simp only [FitsClosed, image_inside,
    mem_forest_iff hα, dot_placement, forall_and]
  simp only [← le_sub_iff_add_le, ← support_le_iff hne hK]
  simp [dot, nZero, nPlus, nMinus, Prod.exists]
  constructor <;> rintro ⟨x,y,ha,hb,hd⟩ <;> exact ⟨x,y,ha,by linarith,by linarith⟩

theorem interior_fit_iff {α : ℝ} (hα : 0 < α ∧ α < Real.pi/2)
    {K : Set Point} (hne : K.Nonempty) (hK : IsCompact K) (θ : ℝ) :
    (∃ t, FitsInterior α θ t K) ↔ gauge α K θ < 2*Real.sin α*Real.cos α := by
  obtain ⟨hs,hc⟩ := sin_cos_pos hα
  rw [gauge, ← translation_interior_algebra _ _ _ _ _ hs hc]
  simp only [FitsInterior, image_inside,
    mem_interior_forest_iff hα, dot_placement, forall_and]
  simp only [← lt_sub_iff_add_lt, ← support_lt_iff hne hK]
  simp [dot, nZero, nPlus, nMinus, Prod.exists]
  constructor <;> rintro ⟨x,y,ha,hb,hd⟩ <;> exact ⟨x,y,ha,by linarith,by linarith⟩

end CurvedProof
end

section


namespace CurvedProof
open Finset

theorem norm_sq (x : Point) : euclideanNorm x ^ 2 = x.1^2 + x.2^2 :=
  Real.sq_sqrt (by positivity)

theorem dot_nonneg_bound (u x : Point) : |dot u x| ≤ euclideanNorm u * euclideanNorm x := by
  have h : (dot u x)^2 ≤ (euclideanNorm u * euclideanNorm x)^2 := by
    rw [mul_pow,norm_sq,norm_sq]
    dsimp [dot]
    nlinarith only [sq_nonneg (u.1*x.2-u.2*x.1)]
  rw [← sq_abs (dot u x)] at h
  exact le_of_sq_le_sq h (mul_nonneg (euclideanNorm_nonneg _) (euclideanNorm_nonneg _))

theorem euclideanNorm_triangle (u v : Point) :
    euclideanNorm (u+v) ≤ euclideanNorm u + euclideanNorm v := by
  apply le_of_sq_le_sq _ (add_nonneg (euclideanNorm_nonneg _) (euclideanNorm_nonneg _))
  have h := (le_abs_self (dot u v)).trans (dot_nonneg_bound u v)
  rw [norm_sq, add_sq, norm_sq, norm_sq]
  dsimp [dot] at *
  nlinarith only [h]

@[simp] theorem euclideanNorm_neg (x : Point) : euclideanNorm (-x) = euclideanNorm x := by
  simp [euclideanNorm]

theorem euclideanDist_triangle (x y z : Point) :
    euclideanDist x z ≤ euclideanDist x y + euclideanDist y z := by
  simpa only [euclideanDist, sub_add_sub_cancel] using euclideanNorm_triangle (x-y) (y-z)

theorem chord_symmetric (x y : Point) : euclideanDist x y = euclideanDist y x := by
  rw [euclideanDist, ← euclideanNorm_neg, neg_sub, euclideanDist]

theorem projection_telescope (n : ℕ) (q V : ℕ → Point)
    (hq : ∑ i ∈ range (n+1), q i = 0) :
    ∑ i ∈ range (n+1), dot (q i) (V i) =
      -∑ i ∈ range n, dot (∑ j ∈ range (i+1), q j) (V (i+1)-V i) := by
  have h₁ := congrArg Prod.fst hq
  have h₂ := congrArg Prod.snd hq
  simp only [Prod.fst_sum, Prod.fst_zero] at h₁
  simp only [Prod.snd_sum, Prod.snd_zero] at h₂
  have px := Finset.sum_range_by_parts' (fun i => (q i).1) (fun i => (V i).1) (n+1)
  have py := Finset.sum_range_by_parts' (fun i => (q i).2) (fun i => (V i).2) (n+1)
  simp only [smul_eq_mul, h₁, h₂, zero_mul, zero_sub, Nat.add_sub_cancel] at px py
  simp only [dot, Prod.fst_sum, Prod.snd_sum, Prod.fst_sub, Prod.snd_sub, sum_add_distrib]
  linarith only [px,py]

theorem projection_length_bound (n : ℕ) (q V : ℕ → Point) (ρ : ℝ)
    (hq : ∑ i ∈ range (n+1), q i = 0)
    (hp : ∀ i < n, euclideanNorm (∑ j ∈ range (i+1), q j) ≤ ρ) :
    ∑ i ∈ range (n+1), dot (q i) (V i) ≤
      ρ * ∑ i ∈ range n, euclideanDist (V (i+1)) (V i) := by
  rw [projection_telescope n q V hq, ← sum_neg_distrib, mul_sum]
  apply sum_le_sum
  intro i hi
  exact (neg_le_abs _).trans ((dot_nonneg_bound _ _).trans
    (mul_le_mul_of_nonneg_right (hp i (mem_range.mp hi)) (euclideanNorm_nonneg _)))

theorem singleton_has_no_base (α : ℝ) :
    ¬ Nonempty (SevenContacts α ⟨0, fun _ => (0,0)⟩) := by
  rintro ⟨h⟩
  have he := congrArg Prod.fst h.right_base
  change 0 = h.baseWidth at he
  exact h.width_pos.ne' he.symm

end CurvedProof
end

section


namespace CurvedProof
open Real Set Finset

theorem support_at_vertex (p : Polygon) (i : Fin (p.n+1)) (u : Point)
    (hi : ∀ j, dot u (p.vertex j) ≤ dot u (p.vertex i)) :
    support p.vertices u = dot u (p.vertex i) := by
  have hn : p.vertices.Nonempty := ⟨_,⟨i,rfl⟩⟩
  have hc : IsCompact p.vertices := (Set.finite_range _).isCompact
  exact le_antisymm ((support_le_iff hn hc _ _).mpr (fun _ ⟨j,hj⟩ => hj ▸ hi j))
    ((support_le_iff hn hc _ _).mp le_rfl _ ⟨i,rfl⟩)

def SevenContacts.atPoint {α : ℝ} {p : Polygon} (h : SevenContacts α p) (j : Contact) :=
  p.vertex (h.index j)

structure ThreeReadings (α : ℝ) (p : Polygon) (h : SevenContacts α p) : Prop where
  base : gauge α p.vertices 0 =
    dot (-sin α,cos α) (h.atPoint .a) + dot (sin α,cos α) (h.atPoint .d)
  right : gauge α p.vertices (π-α) =
    dot (2*sin α*cos α, 1-2*(cos α)^2) (h.atPoint .br) + 2*cos α*dot (-sin α,cos α) (h.atPoint .a)
  left : gauge α p.vertices (π+α) =
    dot (-(2*sin α*cos α), 1-2*(cos α)^2) (h.atPoint .bl) + 2*cos α*dot (sin α,cos α) (h.atPoint .d)

theorem three_readings {α : ℝ} {p : Polygon} (h : SevenContacts α p) : ThreeReadings α p h := by
  let s := sin α
  let c := cos α
  have unit : s^2+c^2=1 := sin_sq_add_cos_sq α
  have A : direction (π/2+α) = (-s,c) := by ext <;> simp [s,c,direction,cos_add,sin_add]
  have D : direction (π/2-α) = (s,c) := by ext <;> simp [s,c,direction,cos_pi_div_two_sub,sin_pi_div_two_sub]
  have Br : direction (2*α-π/2) = (2*s*c,1-2*c^2) := by
    ext <;> simp [s,c,direction,cos_sub_pi_div_two,sin_sub_pi_div_two,sin_two_mul,cos_two_mul]
  have Bl : direction (3*π/2-2*α) = (-(2*s*c),1-2*c^2) := by
    rw [show 3*π/2-2*α = (π/2-2*α)+π by ring]
    ext <;> simp [s,c,direction,cos_add_pi,sin_add_pi,cos_pi_div_two_sub,sin_pi_div_two_sub,sin_two_mul,cos_two_mul]
  have atDir (tag : Contact) (φ : ℝ) (hh : SupportsAt p (h.index tag) φ) :
      support p.vertices (direction φ) = dot (direction φ) (h.atPoint tag) :=
    support_at_vertex p _ _ hh
  have ha := atDir .a _ h.support_a
  have hd := atDir .d _ h.support_d
  have hl := atDir .bl _ h.support_bl
  have hr := atDir .br _ h.support_br
  rw [A] at ha
  rw [D] at hd
  rw [Bl] at hl
  rw [Br] at hr
  have hb : support p.vertices nZero = 0 := by
    rw [support_at_vertex p (h.index .p) _ (by intro j; rw [h.left_base]; simpa [dot,nZero] using h.above_base j)]
    simp [h.left_base,nZero,dot]
  have rn (u : Point) : rotate 0 u = u := by ext <;> simp [rotate]
  have normrp : rotate (-(π-α)) (nPlus α) = nZero := by
    ext <;> simp [rotate,nPlus,nZero] <;> nlinarith [sin_sq_add_cos_sq α]
  have normrm : rotate (-(π-α)) (nMinus α) = (2*s*c,1-2*c^2) := by
    ext <;> simp [rotate,nMinus,s,c] <;> nlinarith [sin_sq_add_cos_sq α]
  have normr0 : rotate (-(π-α)) nZero = (-s,c) := by
    ext <;> simp [rotate,nZero,s,c]
  have normlp : rotate (-(π+α)) (nPlus α) = (-(2*s*c),1-2*c^2) := by
    ext <;> simp [rotate,nPlus,s,c,cos_add,sin_add] <;> nlinarith [sin_sq_add_cos_sq α]
  have normlm : rotate (-(π+α)) (nMinus α) = nZero := by
    ext <;> simp [rotate,nMinus,nZero,cos_add,sin_add] <;> nlinarith [sin_sq_add_cos_sq α]
  have norml0 : rotate (-(π+α)) nZero = (s,c) := by ext <;> simp [rotate,nZero,s,c,cos_add,sin_add]
  constructor
  · simp only [gauge,neg_zero,rn,hb,mul_zero,add_zero]
    change support _ (s,c) + support _ (-s,c) = _
    rw [ha,hd,add_comm]
  · simp only [gauge,normrp,normrm,normr0,hb,hr,ha,zero_add]
    rfl
  · simp only [gauge,normlp,normlm,norml0,hb,hl,hd,add_zero]
    rfl

theorem labeled_projection_bound {ι : Type} [Fintype ι] (p : Polygon)
    (index : ι → Fin (p.n+1)) (q : ι → Point) (ρ : ℝ)
    (hb : ∑ j, q j = 0)
    (hpre : ∀ k < p.n, euclideanNorm (∑ j, if (index j).val ≤ k then q j else 0) ≤ ρ) :
    ∑ j, dot (q j) (p.vertex (index j)) ≤ ρ*p.length := by
  classical
  let f (i : ℕ) : Point := ∑ j, if (index j).val = i then q j else 0
  let V (i : ℕ) : Point := p.vertex ⟨min i p.n,by omega⟩
  have hs (k : ℕ) : ∑ i ∈ range k, f i = ∑ j, if (index j).val < k then q j else 0 := by
    unfold f
    rw [sum_comm]; simp
  have hz : ∑ i ∈ range (p.n+1), f i = 0 := by simpa [hs,(index _).isLt] using hb
  have hp (k : ℕ) (hk : k < p.n) : euclideanNorm (∑ i ∈ range (k+1), f i) ≤ ρ := by
    simpa only [hs,Nat.lt_succ_iff] using hpre k hk
  have work : ∑ i ∈ range (p.n+1), dot (f i) (V i) = ∑ j, dot (q j) (p.vertex (index j)) := by
    have split (i : ℕ) : dot (f i) (V i) = ∑ j, if (index j).val=i then dot (q j) (V i) else 0 := by
      simp only [f,dot,Prod.fst_sum,Prod.snd_sum,Finset.sum_mul,← Finset.sum_add_distrib]
      apply sum_congr rfl; intro j _
      split <;> simp_all
    simp only [split]
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    simp [V,(index j).isLt, Nat.le_of_lt_succ (index j).isLt]
  have hlen : ∑ i ∈ range p.n, euclideanDist (V (i+1)) (V i) = p.length := by
    rw [Finset.sum_range]
    unfold Polygon.length
    apply sum_congr rfl; intro i _
    have h₁ : min (i.val+1) p.n = i.val+1 := min_eq_left i.isLt
    have h₂ : min i.val p.n = i.val := min_eq_left i.isLt.le
    simp only [V,h₁,h₂]
    rfl
  simpa only [work,hlen] using projection_length_bound p.n f V ρ hz hp

end CurvedProof
end

section


namespace CurvedProof
open Real Set

def vCurve (a : ℝ) : Curve where
  toFun t := (a*((t:ℝ)-1/2), a*sqrt 3*min (t:ℝ) (1-(t:ℝ)))
  continuous_toFun := by fun_prop

private theorem v_chord (a : ℝ) (u v : Time) (huv : u ≤ v) :
    euclideanDist (vCurve a v) (vCurve a u) ≤ 2*|a| *((v:ℝ)-(u:ℝ)) := by
  change (u:ℝ) ≤ (v:ℝ) at huv
  let h (t : ℝ) := min t (1-t)
  have hh : |h v-h u| ≤ (v:ℝ)-(u:ℝ) := by
    unfold h
    rcases le_total (v:ℝ) (1-(v:ℝ)) with hv|hv <;>
      rcases le_total (u:ℝ) (1-(u:ℝ)) with hu|hu <;>
      simp only [min_eq_left, min_eq_right, hv, hu, abs_le] <;> constructor <;> linarith
  have hsq := mul_self_le_mul_self (abs_nonneg _) hh
  rw [← sq, sq_abs, ← sq] at hsq
  apply le_of_sq_le_sq _ (by positivity)
  change euclideanNorm (_-_)^2 ≤ _
  rw [norm_sq]
  change (a*((v:ℝ)-1/2)-a*((u:ℝ)-1/2))^2 +
    (a*sqrt 3*h v-a*sqrt 3*h u)^2 ≤ _
  have he : (a*sqrt 3*h v-a*sqrt 3*h u)^2 = a^2*3*(h v-h u)^2 := by
    rw [show a*sqrt 3*h v-a*sqrt 3*h u = (a*sqrt 3)*(h v-h u) by ring,
      mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [he, mul_pow, mul_pow, sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg a)]

theorem v_chordSum_bound (a : ℝ) (p : Subdivision) :
    chordSum (vCurve a) p ≤ 2*|a| := by
  let τ (i : Fin (p.n+1)) : ℝ := p.time i
  have ht : ∑ i : Fin p.n, (τ i.succ - τ i.castSucc) = τ (Fin.last p.n)-τ 0 := by
    rw [Finset.sum_sub_distrib]
    linarith only [Fin.sum_univ_succ τ, Fin.sum_univ_castSucc τ]
  calc
    _ ≤ ∑ i : Fin p.n, 2*|a| *(τ i.succ-τ i.castSucc) := Finset.sum_le_sum fun i _ =>
      v_chord a _ _ (p.ordered (Fin.castSucc_le_succ i))
    _ = 2*|a| *(τ (Fin.last p.n)-τ 0) := by rw [← Finset.mul_sum,ht]
    _ ≤ 2*|a| *1 := mul_le_mul_of_nonneg_left
      (by dsimp [τ]; linarith [(p.time (Fin.last p.n)).2.2,(p.time 0).2.1]) (by positivity)
    _ = _ := mul_one _

def vPath (a : ℝ) : Path :=
  ⟨vCurve a, ⟨2*|a|, fun _ ⟨p,hp⟩ => hp ▸ v_chordSum_bound a p⟩⟩

private def vSubdivision : Subdivision where
  n := 2
  time i := ⟨(i.val:ℝ)/2, by
    constructor
    · positivity
    · have hi : i.val ≤ 2 := by omega
      have h : (i.val:ℝ) ≤ 2 := by exact_mod_cast hi
      linarith⟩
  ordered := by
    intro i j hij
    change (i.val:ℝ)/2 ≤ (j.val:ℝ)/2
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show i.val ≤ j.val from hij)) (by norm_num)

@[simp] private theorem v_time (i : Fin 3) : (vSubdivision.time i : ℝ) = (i.val:ℝ)/2 := rfl

theorem vPath_length (a : ℝ) : (vPath a).length = 2*|a| := by
  apply le_antisymm (csSup_le ⟨0,zero_mem_chordSums _⟩ (fun _ ⟨p,hp⟩ => hp ▸ v_chordSum_bound a p))
  have he : chordSum (vCurve a) vSubdivision = 2*|a| := by
    have seg : Real.sqrt ((a/2)^2 + (a*Real.sqrt 3/2)^2) = |a| := by
      rw [show (a/2)^2 + (a*Real.sqrt 3/2)^2 = a^2 by
        nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
          congrArg (fun x : ℝ => a^2*x) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))],
        Real.sqrt_sq_eq_abs]
    change (∑ i : Fin 2, euclideanDist (vCurve a (vSubdivision.time i.succ)) (vCurve a (vSubdivision.time i.castSucc))) = _
    rw [Fin.sum_univ_two]
    norm_num [vCurve,euclideanDist,euclideanNorm,v_time]
    ring_nf at seg ⊢
    linarith
  rw [← he]
  exact (vPath a).chordSum_le_length vSubdivision

def leftVertex (a : ℝ) : Point := (-a/2,0)
def topVertex (a : ℝ) : Point := (0,a*sqrt 3/2)
def rightVertex (a : ℝ) : Point := (a/2,0)

theorem v_vertices_in_trace (a : ℝ) :
    leftVertex a ∈ (vPath a).trace ∧ topVertex a ∈ (vPath a).trace ∧ rightVertex a ∈ (vPath a).trace := by
  refine ⟨⟨zeroTime,?_⟩, ⟨⟨1/2, by constructor <;> norm_num⟩,?_⟩, ⟨⟨1, by constructor <;> norm_num⟩,?_⟩⟩
  all_goals ext <;> norm_num [vPath,vCurve,zeroTime,leftVertex,topVertex,rightVertex]
  all_goals ring

theorem v_support (a : ℝ) (u : Point) :
    support (vPath a).trace u =
      max (max (dot u (leftVertex a)) (dot u (rightVertex a))) (dot u (topVertex a)) := by
  obtain ⟨hl,ht,hr⟩ := v_vertices_in_trace a
  have major := (support_le_iff (vPath a).trace_nonempty (vPath a).trace_compact u _).mp le_rfl
  apply le_antisymm _ (max_le (max_le (major _ hl) (major _ hr)) (major _ ht))
  apply (support_le_iff (vPath a).trace_nonempty (vPath a).trace_compact u _).mpr
  rintro _ ⟨t,rfl⟩
  let m := max (max (dot u (leftVertex a)) (dot u (rightVertex a))) (dot u (topVertex a))
  have h₁ : dot u (leftVertex a) ≤ m := (le_max_left _ _).trans (le_max_left ..)
  have h₂ : dot u (rightVertex a) ≤ m := (le_max_right _ _).trans (le_max_left ..)
  have h₃ : dot u (topVertex a) ≤ m := le_max_right .. 
  change dot u (vCurve a t) ≤ m
  by_cases hh : (t:ℝ) ≤ 1-(t:ℝ)
  · have hlin : dot u (vCurve a t) =
        (1-2*(t:ℝ))*dot u (leftVertex a) + 2*(t:ℝ)*dot u (topVertex a) := by
      simp [vCurve,dot,leftVertex,topVertex,min_eq_left hh]; ring
    rw [hlin]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-2*(t:ℝ) by linarith),
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2*(t:ℝ) by linarith [t.2.1])]
  · have hlin : dot u (vCurve a t) =
        (2*(t:ℝ)-1)*dot u (rightVertex a) + (2-2*(t:ℝ))*dot u (topVertex a) := by
      simp [vCurve,dot,rightVertex,topVertex,min_eq_right (le_of_not_ge hh)]; ring
    rw [hlin]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*(t:ℝ)-1 by linarith),
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2-2*(t:ℝ) by linarith [t.2.2])]

end CurvedProof
end

section


namespace CurvedProof

namespace Algebra

def Q (c : ℝ) : ℝ := 16*c^5 - 8*c^4 - 20*c^3 + 10*c^2 + 4*c - 1
def F (c : ℝ) : ℝ := 8*c^3 - 6*c + 1
def J (c : ℝ) : ℝ := 1 - 4*c + 4*c^3
def H (c : ℝ) : ℝ := 2 + c - 10*c^2 + 8*c^4
def D (c : ℝ) : ℝ := 8*c^3 - 4*c^2 - 8*c + 5
def V (c : ℝ) : ℝ := 1 - 2*c^2
def R (c : ℝ) : ℝ := 8*c^5 + 4*c^4 - 14*c^3 - 2*c^2 + 6*c - 1

theorem Q_at_lower :
    Q ((1941 : ℝ)/10000) =
      -(328632753119299 : ℝ)/6250000000000000000 := by
  norm_num [Q]

theorem Q_at_upper :
    Q ((971 : ℝ)/5000) =
      (97168278941351 : ℝ)/195312500000000000 := by
  norm_num [Q]

theorem R_at_upper :
    R ((39 : ℝ)/200) = -(72761701 : ℝ)/40000000000 := by
  norm_num [R]

theorem J_factor (c : ℝ) : J c + 4*(1-c)^2*(1+c) = D c := by
  dsimp [J, D]
  ring

theorem J_cubic (c : ℝ) : J c = 2*c*V c + F c := by
  dsimp [J, V, F]
  ring

theorem H_factor (c s : ℝ) (hs : s^2 = 1-c^2) :
    H c - 2*s^2*V c = c*J c := by
  rw [hs]
  dsimp [H, V, J]
  ring

theorem D_factor (c s : ℝ) (hs : s^2 = 1-c^2) :
    (V c)^2 + 4*s^2*(1-c)^2 = D c := by
  rw [hs]
  dsimp [V, D]
  ring

theorem tangent_numerator (c s : ℝ) :
    2*s*(1-c)*(c*(3-4*c^2)) - s*(1-4*c^2)*V c = -s*F c := by
  dsimp [V, F]
  ring

theorem tangent_denominator (c s : ℝ) (hs : s^2 = 1-c^2) :
    c*(3-4*c^2)*V c + 2*s^2*(1-c)*(1-4*c^2) = H c := by
  rw [hs]
  dsimp [V, H]
  ring

theorem segment_numerator (c s : ℝ) (hs : s^2 = 1-c^2) :
    (V c)^2 - 4*c*s^2*(1-c) = J c := by
  rw [hs]
  dsimp [V, J]
  ring

def dividedDifference (x y : ℝ) : ℝ :=
  16*(y^4 + y^3*x + y^2*x^2 + y*x^3 + x^4) -
  8*(y^3 + y^2*x + y*x^2 + x^3) -
  20*(y^2 + y*x + x^2) + 10*(y+x) + 4

theorem Q_difference (x y : ℝ) :
    Q y - Q x = (y-x)*dividedDifference x y := by
  dsimp [Q, dividedDifference]
  ring

theorem dividedDifference_lower (x y : ℝ)
    (hx : (1 : ℝ)/6 ≤ x ∧ x ≤ (1 : ℝ)/5)
    (hy : (1 : ℝ)/6 ≤ y ∧ y ≤ (1 : ℝ)/5) :
    (1754 : ℝ)/375 ≤ dividedDifference x y := by
  obtain ⟨hxl, hxu⟩ := hx
  obtain ⟨hyl, hyu⟩ := hy
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hpos : 0 ≤ 16*(y^4 + y^3*x + y^2*x^2 + y*x^3 + x^4) := by positivity
  have mon₂ (a b : ℝ) (ha : a ≤ 1/5) (hb : b ≤ 1/5) (hb₀ : 0 ≤ b) :
      a*b ≤ 1/25 := by
    calc
      _ ≤ (1/5 : ℝ)*(1/5) := mul_le_mul ha hb hb₀ (by norm_num)
      _ = _ := by norm_num
  have mon₃ (a b : ℝ) (ha : a ≤ 1/25) (hb : b ≤ 1/5) (hb₀ : 0 ≤ b) :
      a*b ≤ 1/125 := by
    calc
      _ ≤ (1/25 : ℝ)*(1/5) := mul_le_mul ha hb hb₀ (by norm_num)
      _ = _ := by norm_num
  have xx := mon₂ x x hxu hxu hx0
  have xy := mon₂ x y hxu hyu hy0
  have yy := mon₂ y y hyu hyu hy0
  dsimp [dividedDifference]
  linarith [mon₃ _ _ xx hxu hx0, mon₃ _ _ xx hyu hy0,
    mon₃ _ _ yy hxu hx0, mon₃ _ _ yy hyu hy0]

theorem Q_strict_increase {x y : ℝ}
    (hx : (1 : ℝ)/6 ≤ x ∧ x ≤ (1 : ℝ)/5)
    (hy : (1 : ℝ)/6 ≤ y ∧ y ≤ (1 : ℝ)/5)
    (hxy : x < y) : Q x < Q y := by
  have hd : 0 < dividedDifference x y :=
    lt_of_lt_of_le (by norm_num) (dividedDifference_lower x y hx hy)
  have hp := mul_pos (sub_pos.mpr hxy) hd
  rw [← Q_difference] at hp
  linarith

theorem early_disk_radii :
    ((841 : ℝ)/1000)^2 + ((257 : ℝ)/500)^2 < ((99 : ℝ)/100)^2 ∧
    ((841 : ℝ)/1000)^2 + ((1 : ℝ)/2)^2 < ((99 : ℝ)/100)^2 ∧
    ((39 : ℝ)/250)^2 + ((613 : ℝ)/1000)^2 < ((99 : ℝ)/100)^2 ∧
    ((117 : ℝ)/200)^2 + ((113 : ℝ)/200)^2 < ((99 : ℝ)/100)^2 ∧
    ((32 : ℝ)/125)^2 + ((189 : ℝ)/200)^2 < ((99 : ℝ)/100)^2 := by
  norm_num

end Algebra

def EndpointRoot (x : ℝ) : Prop :=
  (1941 : ℝ)/10000 < x ∧ x < (971 : ℝ)/5000 ∧ Algebra.Q x = 0

theorem endpoint_root_exists : ∃ x : ℝ, EndpointRoot x := by
  let lo : ℝ := 1941 / 10000
  let hi : ℝ := 971 / 5000
  have hlo : Algebra.Q lo < 0 := by
    dsimp [lo]
    rw [Algebra.Q_at_lower]
    norm_num
  have hhi : 0 < Algebra.Q hi := by
    dsimp [hi]
    rw [Algebra.Q_at_upper]
    norm_num
  have hab : lo ≤ hi := by norm_num [lo, hi]
  have hcont : Continuous Algebra.Q := by
    unfold Algebra.Q
    fun_prop
  have hz : (0 : ℝ) ∈ Set.Icc (Algebra.Q lo) (Algebra.Q hi) :=
    ⟨le_of_lt hlo, le_of_lt hhi⟩
  obtain ⟨x, hx, hqx⟩ := intermediate_value_Icc hab hcont.continuousOn hz
  have hxl : lo < x := by
    by_contra hnot
    have he : x = lo := by linarith [hx.1]
    rw [he] at hqx
    linarith
  have hxh : x < hi := by
    by_contra hnot
    have he : x = hi := by linarith [hx.2]
    rw [he] at hqx
    linarith
  exact ⟨x, hxl, hxh, hqx⟩

theorem endpoint_root_unique {x y : ℝ} (hx : EndpointRoot x) (hy : EndpointRoot y) :
    x = y := by
  have hxsmall : (1 : ℝ)/6 ≤ x ∧ x ≤ (1 : ℝ)/5 := by
    constructor <;> linarith [hx.1, hx.2.1]
  have hysmall : (1 : ℝ)/6 ≤ y ∧ y ≤ (1 : ℝ)/5 := by
    constructor <;> linarith [hy.1, hy.2.1]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hq := Algebra.Q_strict_increase hxsmall hysmall hlt
    linarith [hx.2.2, hy.2.2]
  · have hq := Algebra.Q_strict_increase hysmall hxsmall hgt
    linarith [hx.2.2, hy.2.2]

def cStar : ℝ := Classical.choose endpoint_root_exists

theorem cStar_spec : EndpointRoot cStar :=
  Classical.choose_spec endpoint_root_exists

theorem cStar_is_unique : ∃! x : ℝ, EndpointRoot x := by
  exact ⟨cStar, cStar_spec, fun x hx => endpoint_root_unique hx cStar_spec⟩

def alphaStar : ℝ := Real.arccos cStar
def alpha80 : ℝ := 4 * Real.pi / 9

def ValidAngle (α : ℝ) : Prop := alphaStar ≤ α ∧ α ≤ alpha80


end CurvedProof
end

section
namespace CurvedProof
open Real Set
open CurvedProof.Algebra

theorem alpha80_range : 0 < alpha80 ∧ alpha80 < π/2 := by
  dsimp [alpha80]
  constructor <;> linarith [Real.pi_pos]

theorem cos80_cubic : F (cos alpha80) = 0 := by
  have h := cos_three_mul alpha80
  rw [show 3*alpha80 = π/3 + π by unfold alpha80; ring, cos_add_pi, cos_pi_div_three] at h
  unfold F
  linarith

theorem cubic_antitone : StrictAntiOn F (Ico 0 (1/2 : ℝ)) := by
  intro x hx y hy hxy
  have hx₀ := hx.1
  have hy₀ := hy.1
  have hx₂ := mul_self_lt_mul_self hx₀ hx.2
  have hy₂ := mul_self_lt_mul_self hy₀ hy.2
  have hprod := mul_le_mul_of_nonneg_right hxy.le hy₀
  have hh : 8*(x^2+x*y+y^2)-6 < 0 := by nlinarith only [hx₂, hy₂, hprod]
  have he : F y - F x = (y-x)*(8*(x^2+x*y+y^2)-6) := by unfold F; ring
  linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hh]

theorem angle80_bounds : 0.173 < cos alpha80 ∧ cos alpha80 < 0.175 ∧ 0.98 < sin alpha80 := by
  have ha := alpha80_range
  have hc := cos_pos_of_mem_Ioo (show alpha80 ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos], ha.2⟩)
  have hhalf := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ π/3 by positivity)
    (show alpha80 ≤ π by linarith [ha.2, pi_pos]) (show π/3 < alpha80 by dsimp [alpha80]; linarith [pi_pos])
  rw [cos_pi_div_three] at hhalf
  have hm : cos alpha80 ∈ Ico 0 (1/2 : ℝ) := ⟨hc.le,hhalf⟩
  have hlo : 0.173 < cos alpha80 := by
    apply (cubic_antitone.lt_iff_gt hm (show (0.173:ℝ) ∈ Ico 0 (1/2:ℝ) by constructor <;> norm_num)).mp
    rw [cos80_cubic]; norm_num [F]
  have hhi : cos alpha80 < 0.175 := by
    apply (cubic_antitone.lt_iff_gt (show (0.175:ℝ) ∈ Ico 0 (1/2:ℝ) by constructor <;> norm_num) hm).mp
    rw [cos80_cubic]; norm_num [F]
  have hsin := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have hc₂ := mul_self_lt_mul_self hc.le hhi
  refine ⟨hlo, hhi, ?_⟩
  by_contra! h
  nlinarith [mul_self_le_mul_self hsin.le h, cos_sq_add_sin_sq alpha80]

theorem endpoint_cos : cos alphaStar = cStar := by
  apply cos_arccos <;> linarith [cStar_spec.1, cStar_spec.2.1]

theorem endpoint_angle_bounds : 13*π/30 < alphaStar ∧ alphaStar < alpha80 := by
  have hs : 0.195 < sin (π/15) := by
    have h := sin_gt_sub_cube (x := 1/5) (by norm_num)
    have hm := sin_lt_sin_of_lt_of_le_pi_div_two
      (show -(π/2) ≤ 1/5 by linarith [pi_pos])
      (show π/15 ≤ π/2 by linarith [pi_pos])
      (show (1:ℝ)/5 < π/15 by linarith [pi_gt_three])
    linarith
  have hcos : cos (13*π/30) = sin (π/15) := by
    rw [show 13*π/30 = π/2-π/15 by ring, cos_pi_div_two_sub]
  have hs0 : 0 ≤ alphaStar := arccos_nonneg _
  have hsπ : alphaStar ≤ π := arccos_le_pi _
  have ha := alpha80_range
  constructor
  · apply (strictAntiOn_cos.lt_iff_gt ⟨hs0,hsπ⟩
      (show 13*π/30 ∈ Icc 0 π by constructor <;> linarith [pi_pos])).mp
    rw [endpoint_cos, hcos]; linarith [cStar_spec.2.1]
  · apply (strictAntiOn_cos.lt_iff_gt
      (show alpha80 ∈ Icc 0 π from ⟨ha.1.le, by linarith [ha.2,pi_pos]⟩) ⟨hs0,hsπ⟩).mp
    rw [endpoint_cos]; linarith [angle80_bounds.2.1, cStar_spec.1]

theorem valid_angle_bounds {α : ℝ} (h : ValidAngle α) :
    13*π/30 < α ∧ α ≤ alpha80 ∧ 0 < α ∧ α < π/2 :=
  ⟨endpoint_angle_bounds.1.trans_le h.1, h.2,
   by linarith [h.1,endpoint_angle_bounds.1,pi_pos], h.2.trans_lt alpha80_range.2⟩

theorem interval_cosine {α : ℝ} (h : ValidAngle α) :
    cos alpha80 ≤ cos α ∧ cos α ≤ cStar ∧ 0.173 < cos α ∧ cos α < 0.195 := by
  have ha := valid_angle_bounds h
  have hl := cos_le_cos_of_nonneg_of_le_pi ha.2.2.1.le
    (show alpha80 ≤ π by linarith [alpha80_range.2,pi_pos]) h.2
  have hu := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg cStar)
    (show α ≤ π by linarith [ha.2.2.2,pi_pos]) h.1
  change cos α ≤ cos alphaStar at hu
  rw [endpoint_cos] at hu
  exact ⟨hl,hu,angle80_bounds.1.trans_le hl,by linarith [cStar_spec.2.1]⟩

theorem coarse_parameters {α : ℝ} (h : ValidAngle α) :
    0.98 < sin α ∧ 0 < V (cos α) ∧ 1.75 < H (cos α) ∧ 3.25 < D (cos α) ∧
      0 < J (cos α) ∧ J (cos α) < 1/3 ∧ -(1/9) < F (cos α) ∧ F (cos α) ≤ 0 := by
  obtain ⟨hbase, _, hl, hu⟩ := interval_cosine h
  have hcs : cos α ∈ Ico 0 (1/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hbs : cos alpha80 ∈ Ico 0 (1/2 : ℝ) :=
    ⟨by linarith [angle80_bounds.1],by linarith [angle80_bounds.2.1]⟩
  have hF := cubic_antitone.antitoneOn hbs hcs hbase
  rw [cos80_cubic] at hF
  have hFu := cubic_antitone hcs (show (0.195 : ℝ) ∈ Ico 0 (1/2 : ℝ) by constructor <;> norm_num) hu
  have hs := sin_pos_of_pos_of_lt_pi (valid_angle_bounds h).2.2.1
    (by linarith [(valid_angle_bounds h).2.2.2,pi_pos])
  have hsin : 0.98 < sin α := by
    by_contra! hh
    nlinarith [mul_self_lt_mul_self hcs.1 hu, mul_self_le_mul_self hs.le hh, cos_sq_add_sin_sq α]
  have jhi : J (cos α) < 0.3333 := by
    unfold J
    dyadic_interval +kernel [prec := 18, binSplit := 2]
  refine ⟨hsin, ?_, ?_, ?_, ?_, by linarith, ?_, hF⟩
  · unfold V; dyadic_interval +kernel [prec := 18]
  · unfold H; dyadic_interval +kernel [prec := 18]
  · unfold D; dyadic_interval +kernel [prec := 18]
  · unfold J; dyadic_interval +kernel [prec := 18]
  · unfold F
    norm_num [F] at hFu
    linarith

end CurvedProof
end

section


namespace CurvedProof.Equilateral
open Real Set

def d : ℝ := π/9
theorem d_pos : 0 < d := by unfold d; positivity
theorem pi_eq : π = 9*d := by unfold d; ring
theorem alpha_eq : alpha80 = 4*d := by unfold alpha80 d; ring

theorem sinusoid_endpoint_minimum (A B l r : ℝ) (hlr : l < r)
    (hpos : ∀ x ∈ Icc l r, 0 < A*cos x+B*sin x) (hend : A*cos l+B*sin l = A*cos r+B*sin r) :
    ∀ x ∈ Icc l r, A*cos l+B*sin l ≤ A*cos x+B*sin x ∧
      (A*cos x+B*sin x = A*cos l+B*sin l ↔ x=l ∨ x=r) := by
  let g (x : ℝ) := A*cos x+B*sin x
  have endpt {x : ℝ} (hx : x ∈ Icc l r) (hm : ∀ y ∈ Icc l r, g x ≤ g y) : x=l ∨ x=r := by
    by_contra! h
    have h₁ : l < x := lt_of_le_of_ne hx.1 h.1.symm
    have h₂ : x < r := lt_of_le_of_ne hx.2 h.2
    let ε := min (x-l) (min (r-x) (π/2))
    have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by positivity))
    have he₁ : ε ≤ x-l := min_le_left .. 
    have he₂ : ε ≤ r-x := (min_le_right ..).trans (min_le_left ..)
    have heπ : ε ≤ π/2 := (min_le_right ..).trans (min_le_right ..)
    have hcos := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (show ε ≤ π by linarith [pi_pos]) hε
    rw [cos_zero] at hcos
    have hl := hm (x-ε) ⟨by linarith,by linarith⟩
    have hr := hm (x+ε) ⟨by linarith,by linarith⟩
    have hsum : g (x-ε)+g (x+ε) = 2*cos ε*g x := by
      simp only [g,cos_sub,sin_sub,cos_add,sin_add]; ring
    have hneg := mul_pos (sub_pos.mpr hcos) (hpos x hx)
    change 0 < (1-cos ε)*g x at hneg
    linarith
  have cont : Continuous g := by unfold g; fun_prop
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hlr.le) cont.continuousOn
  have he : g z = g l := by
    rcases endpt hz hmin with rfl | rfl
    · rfl
    · exact hend.symm
  intro x hx
  have low (y : ℝ) (hy : y ∈ Icc l r) : g l ≤ g y := he ▸ hmin hy
  refine ⟨low x hx, ?_⟩
  constructor
  · intro h
    change g x = g l at h
    exact endpt hx (fun y hy => h.symm ▸ low y hy)
  · rintro (rfl|rfl)
    · rfl
    · exact hend.symm

def k (u : ℝ) := max (max (cos u) (cos (u-6*d))) (cos (u+6*d))
def F (x : ℝ) := k (x-d)+k (x+d)+2*cos alpha80*k x

theorem k_even (x : ℝ) : k (-x) = k x := by
  simp only [k,show -x-6*d = -(x+6*d) by ring,show -x+6*d = -(x-6*d) by ring,cos_neg]
  ac_rfl

theorem k_period : Function.Periodic k (6*d) := by
  intro x
  simp only [k, add_sub_cancel_right]
  rw [show x+6*d+6*d = (x-6*d)+2*π by rw [pi_eq]; ring, cos_add_two_pi]
  ac_rfl

theorem F_even (x : ℝ) : F (-x) = F x := by
  simp only [F,show -x-d = -(x+d) by ring,show -x+d = -(x-d) by ring,k_even]
  ring

theorem F_period : Function.Periodic F (6*d) := by
  intro x
  simp only [F,show x+6*d-d=(x-d)+6*d by ring,show x+6*d+d=(x+d)+6*d by ring,k_period (x-d), k_period (x+d), k_period x]

theorem k_base {x : ℝ} (hl : -3*d ≤ x) (hr : x ≤ 3*d) : k x = cos x := by
  have hpos (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 3*d) : k y = cos y := by
    have h₁ := cos_le_cos_of_nonneg_of_le_pi hy (show 6*d-y ≤ π by linarith [pi_eq,d_pos])
      (show y ≤ 6*d-y by linarith)
    have h₂ := cos_le_cos_of_nonneg_of_le_pi hy (show y+6*d ≤ π by linarith [pi_eq])
      (show y ≤ y+6*d by linarith [d_pos])
    rw [k,← cos_neg (y-6*d),show -(y-6*d)=6*d-y by ring,
      max_eq_left h₁,max_eq_left h₂]
  rcases le_total 0 x with hx | hx
  · exact hpos x hx hr
  · rw [← k_even x, hpos (-x) (by linarith) (by linarith),cos_neg]

theorem F_first {x : ℝ} (h₁ : 0 ≤ x) (h₂ : x ≤ 2*d) :
    F x = 2*(cos d + cos alpha80)*cos x := by
  rw [F,k_base (x := x-d) (by linarith [d_pos]) (by linarith [d_pos]),
    k_base (x := x+d) (by linarith [d_pos]) (by linarith),
    k_base (x := x) (by linarith [d_pos]) (by linarith [d_pos]),cos_sub,cos_add]
  ring

theorem F_second {x : ℝ} (h₁ : 2*d ≤ x) (h₂ : x ≤ 3*d) :
    F x = (2*cos (2*d)*cos (3*d) + 2*cos alpha80)*cos x +
        (2*cos (2*d)*sin (3*d))*sin x := by
  have hp : k (x+d) = k (x-5*d) := by
    rw [show x+d = (x-5*d)+6*d by ring,k_period]
  rw [F,hp,k_base (x := x-d) (by linarith [d_pos]) (by linarith [d_pos]),
    k_base (x := x-5*d) (by linarith) (by linarith [d_pos]),
    k_base (x := x) (by linarith [d_pos]) h₂]
  rw [show x-d=(x-3*d)+2*d by ring,show x-5*d=(x-3*d)-2*d by ring]
  simp only [cos_add,cos_sub]
  ring

private theorem trig_endpoints :
    cos d + cos alpha80 = sqrt 3 * sin (2*d) ∧
    2*cos (2*d)+cos alpha80 = sqrt 3 * sin alpha80 := by
  constructor
  · nth_rw 1 [show d=π/3-2*d by rw [pi_eq]; ring]
    rw [show alpha80=π-(π/3+2*d) by rw [alpha_eq,pi_eq]; ring,
      cos_pi_sub,cos_sub,cos_add,sin_pi_div_three,cos_pi_div_three]
    ring
  · rw [show 2*d=π-(alpha80+π/3) by rw [alpha_eq,pi_eq]; ring,cos_pi_sub,
      cos_add,cos_pi_div_three,sin_pi_div_three]
    ring

theorem F_at_two : F (2*d) = sqrt 3 * sin alpha80 := by
  rw [F_first (by linarith [d_pos]) le_rfl,trig_endpoints.1]
  rw [show alpha80=2*(2*d) by rw [alpha_eq]; ring, sin_two_mul (2*d)]
  ring

theorem F_at_three : F (3*d) = sqrt 3 * sin alpha80 := by
  rw [F_second (by linarith [d_pos]) le_rfl,← trig_endpoints.2]
  have ht : 3*d = π/3 := by unfold d; ring
  rw [ht,cos_pi_div_three,sin_pi_div_three]
  nlinarith only [congrArg (fun z : ℝ => z*cos (2*d)) (sq_sqrt (by norm_num : (0:ℝ)≤3))]

theorem F_on_sector {x : ℝ} (h₁ : 0 ≤ x) (h₂ : x ≤ 3*d) :
    sqrt 3 * sin alpha80 ≤ F x ∧ (F x = sqrt 3 * sin alpha80 ↔ x=2*d ∨ x=3*d) := by
  have hA : 0 < 2*(cos d + cos alpha80) := by
    have hd := cos_pos_of_mem_Ioo (x := d) ⟨by linarith [pi_eq,d_pos],by linarith [pi_eq,d_pos]⟩
    linarith [angle80_bounds.1]
  rcases lt_or_ge x (2*d) with hx|hx
  · have hcos := cos_lt_cos_of_nonneg_of_le_pi h₁ (show 2*d ≤ π by linarith [pi_eq,d_pos]) hx
    have hm := mul_lt_mul_of_pos_left hcos hA
    rw [← F_first h₁ hx.le, ← F_first (by linarith [d_pos]) le_rfl,F_at_two] at hm
    exact ⟨hm.le, ⟨fun h => (hm.ne' h).elim,fun h => by rcases h with h|h <;> linarith [d_pos]⟩⟩
  · let A := 2*cos (2*d)*cos (3*d) + 2*cos alpha80
    let B := 2*cos (2*d)*sin (3*d)
    have hh {y : ℝ} (hy : y ∈ Icc (2*d) (3*d)) : F y = A*cos y+B*sin y := F_second hy.1 hy.2
    have hd : 2*d < 3*d := by linarith [d_pos]
    have hL := hh (show 2*d ∈ Icc (2*d) (3*d) from ⟨le_rfl,hd.le⟩)
    have hR := hh (show 3*d ∈ Icc (2*d) (3*d) from ⟨hd.le,le_rfl⟩)
    rw [F_at_two] at hL
    rw [F_at_three] at hR
    have hpos (y : ℝ) (hy : y ∈ Icc (2*d) (3*d)) : 0 < A*cos y+B*sin y := by
      have hc (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 3*d) : 0 < cos z :=
        cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_eq,d_pos]⟩
      have hs (z : ℝ) (hz : 0 < z) (hz' : z ≤ 3*d) : 0 < sin z :=
        sin_pos_of_pos_of_lt_pi hz (by linarith [pi_eq,d_pos])
      have h₂d : 0 < 2*d := by linarith [d_pos]
      have h₃d := h₂d.trans hd
      have hyy := h₂d.trans_le hy.1
      have hc₂ := hc _ h₂d.le hd.le
      have hc₃ := hc _ h₃d.le le_rfl
      have hcy := hc _ hyy.le hy.2
      have hs₃ := hs _ h₃d le_rfl
      have hsy := hs _ hyy hy.2
      have hcα : 0 < cos alpha80 := by linarith [angle80_bounds.1]
      dsimp [A,B]; positivity
    rw [hh ⟨hx,h₂⟩,hL]
    exact sinusoid_endpoint_minimum A B _ _ hd hpos (hL.symm.trans hR) x ⟨hx,h₂⟩

theorem all_angles (x : ℝ) : sqrt 3 * sin alpha80 ≤ F x ∧
    (F x = sqrt 3 * sin alpha80 ↔
      ∃ n : ℤ, x = 6*d*n + 2*d ∨ x = 6*d*n + 3*d ∨ x = 6*d*n - 2*d) := by
  let n : ℤ := ⌊(x+3*d)/(6*d)⌋
  let y := x - n*(6*d)
  have hper : 0 < 6*d := by linarith [d_pos]
  have hlo := (le_div_iff₀ hper).mp (Int.floor_le ((x+3*d)/(6*d)))
  have hhi := (div_lt_iff₀ hper).mp (Int.lt_floor_add_one ((x+3*d)/(6*d)))
  change (n:ℝ)*(6*d) ≤ x+3*d at hlo
  change x+3*d < ((n:ℝ)+1)*(6*d) at hhi
  have hy₁ : -3*d ≤ y := by unfold y; linarith
  have hy₂ : y < 3*d := by unfold y; linarith
  have hf : F y = F x := F_period.sub_int_mul_eq n
  have hab : F |y| = F x := by
    rcases le_total 0 y with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h,F_even]
  obtain ⟨hb,he⟩ := F_on_sector (abs_nonneg y) (abs_le.mpr ⟨by linarith,hy₂.le⟩)
  rw [hab] at hb he
  refine ⟨hb,?_,?_⟩
  · intro h
    rcases he.mp h with h|h
    · rcases le_total 0 y with hy|hy
      · rw [abs_of_nonneg hy] at h
        exact ⟨n,Or.inl (by unfold y at h; linarith)⟩
      · rw [abs_of_nonpos hy] at h
        exact ⟨n,Or.inr (Or.inr (by unfold y at h; linarith))⟩
    · rcases le_total 0 y with hy|hy
      · rw [abs_of_nonneg hy] at h; linarith
      · rw [abs_of_nonpos hy] at h
        refine ⟨n-1,Or.inr (Or.inl ?_)⟩
        push_cast; unfold y at h; linarith
  · rintro ⟨m,hh|hh|hh⟩
    · rw [hh,show 6*d*(m:ℝ)+2*d = 2*d+(m:ℝ)*(6*d) by ring,
        F_period.int_mul m,F_at_two]
    · rw [hh,show 6*d*(m:ℝ)+3*d = 3*d+(m:ℝ)*(6*d) by ring,
        F_period.int_mul m,F_at_three]
    · rw [hh,show 6*d*(m:ℝ)-2*d = -(2*d)+(m:ℝ)*(6*d) by ring,
        F_period.int_mul m,F_even,F_at_two]

end CurvedProof.Equilateral
end

section


namespace CurvedProof
open Set
open scoped BigOperators

theorem sorted_samples (times : Finset Time) (h : times.Nonempty) :
    ∃ p : Subdivision, Set.range p.time = (times : Set Time) := by
  have hc : 0 < times.card := Finset.card_pos.mpr h
  have hn : times.card = (times.card - 1) + 1 := by omega
  exact ⟨⟨times.card - 1, times.orderEmbOfFin hn, (times.orderEmbOfFin hn).monotone⟩,
    times.range_orderEmbOfFin hn⟩

def samplePolygon (γ : Path) (p : Subdivision) : Polygon :=
  ⟨p.n, fun i => γ.curve (p.time i)⟩

private def testProjection (α : ℝ) (γ : Path) (t : Fin 3 → Time) (φ : ℝ) : ℝ :=
  dot (rotate φ (nPlus α)) (γ.curve (t 0)) +
  dot (rotate φ (nMinus α)) (γ.curve (t 1)) +
  2 * Real.cos α * dot (rotate φ nZero) (γ.curve (t 2))

theorem polygonal_transfer {α κ : ℝ} (hc : 0 ≤ Real.cos α) (hκ : 0 ≤ κ)
    (hpoly : ∀ p : Polygon, ∃ θ, gauge α p.vertices θ ≤ κ * p.length) (γ : Path) :
    ∃ θ, gauge α γ.trace θ ≤ κ * γ.length := by
  classical
  let tests (t : Fin 3 → Time) := {φ : ℝ | testProjection α γ t φ ≤ κ * γ.length}
  have hclosed (t) : IsClosed (tests t) := by
    change IsClosed {φ : ℝ | testProjection α γ t φ ≤ κ * γ.length}
    apply isClosed_le (f := fun φ => testProjection α γ t φ) _ continuous_const
    unfold testProjection dot rotate
    fun_prop
  have hfinite (family : Finset (Fin 3 → Time)) :
      (Icc (0 : ℝ) (2 * Real.pi) ∩ ⋂ t ∈ family, tests t).Nonempty := by
    let times := insert zeroTime (family.biUnion fun t => Finset.univ.image t)
    obtain ⟨p,hp⟩ := sorted_samples times ⟨_, Finset.mem_insert_self ..⟩
    let polygon := samplePolygon γ p
    obtain ⟨θ,hθ⟩ := hpoly polygon
    obtain ⟨φ,hφ,he⟩ := rotation_one_turn (-θ)
    refine ⟨φ, ⟨hφ.1,hφ.2.le⟩, ?_⟩
    simp only [Set.mem_iInter]
    intro t ht
    have hin (j : Fin 3) : γ.curve (t j) ∈ polygon.vertices := by
      have hj : t j ∈ times := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨t, ht, Finset.mem_image.mpr ⟨j,Finset.mem_univ _, rfl⟩⟩)
      have hr : t j ∈ Set.range p.time := hp.symm ▸ hj
      obtain ⟨i,hi⟩ := hr
      exact ⟨i, congrArg γ.curve hi⟩
    have hn : polygon.vertices.Nonempty := ⟨_,hin 0⟩
    have hk : IsCompact polygon.vertices := (Set.finite_range _).isCompact
    have major (j : Fin 3) (u : Point) :
        dot (rotate φ u) (γ.curve (t j)) ≤ support polygon.vertices (rotate (-θ) u) := by
      rw [he u]
      exact (support_le_iff hn hk _ _).mp le_rfl _ (hin j)
    change testProjection α γ t φ ≤ _
    unfold testProjection
    apply le_trans (add_le_add (add_le_add (major 0 _) (major 1 _))
      (mul_le_mul_of_nonneg_left (major 2 _) (by positivity : 0 ≤ 2 * Real.cos α)))
    exact hθ.trans (mul_le_mul_of_nonneg_left (γ.chordSum_le_length p) hκ)
  obtain ⟨φ,_,hm⟩ := isCompact_Icc.inter_iInter_nonempty tests hclosed hfinite
  obtain ⟨_, ⟨i,rfl⟩,hi,_⟩ := support_attained γ.trace_nonempty γ.trace_compact (rotate φ (nPlus α))
  obtain ⟨_, ⟨j,rfl⟩,hj,_⟩ := support_attained γ.trace_nonempty γ.trace_compact (rotate φ (nMinus α))
  obtain ⟨_, ⟨k,rfl⟩,hk,_⟩ := support_attained γ.trace_nonempty γ.trace_compact (rotate φ nZero)
  refine ⟨-φ, ?_⟩
  simp only [gauge, neg_neg, hi, hj, hk]
  exact (Set.mem_iInter.mp hm ![i,j,k])

end CurvedProof
end

section


namespace CurvedProof
open Real Set
open Equilateral

theorem v_gauge_scale {a : ℝ} (ha : 0 ≤ a) (α θ : ℝ) :
    gauge α (vPath a).trace θ = a*gauge α (vPath 1).trace θ := by
  have hv (u : Point) : support (vPath a).trace u = a*support (vPath 1).trace u := by
    simp only [v_support,mul_max_of_nonneg _ _ ha]
    congr 2 <;> simp [dot,leftVertex,rightVertex,topVertex] <;> ring
  simp only [gauge,hv]
  ring

theorem equilateral_direction_support (x : ℝ) :
    sqrt 3 * support (vPath 1).trace (direction x) =
      sin x/2 + Equilateral.k (x-π/2) := by
  have h6 : 6*d = π-π/3 := by unfold d; ring
  have hcos : cos (6*d) = -(1/2) := by rw [h6,cos_pi_sub,cos_pi_div_three]
  have hsin : sin (6*d) = sqrt 3/2 := by rw [h6,sin_pi_sub,sin_pi_div_three]
  have h₀ : sqrt 3 * dot (direction x) (topVertex 1) = sin x/2+cos (x-π/2) := by
    simp [topVertex,direction,dot,cos_sub_pi_div_two]
    nlinarith [congrArg (fun z : ℝ => sin x*z) (sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))]
  have h₁ : sqrt 3 * dot (direction x) (leftVertex 1) = sin x/2+cos ((x-π/2)-6*d) := by
    rw [cos_sub (x-π/2),cos_sub_pi_div_two,sin_sub_pi_div_two,hcos,hsin]
    simp [leftVertex,direction,dot]; ring
  have h₂ : sqrt 3 * dot (direction x) (rightVertex 1) = sin x/2+cos ((x-π/2)+6*d) := by
    rw [cos_add (x-π/2),cos_sub_pi_div_two,sin_sub_pi_div_two,hcos,hsin]
    simp [rightVertex,direction,dot]; ring
  simp only [v_support,mul_max_of_nonneg _ _ (sqrt_nonneg 3),k,
    ← max_add_add_left,h₀,h₁,h₂]
  ac_rfl

theorem rotate_direction (φ x : ℝ) : rotate φ (direction x) = direction (x+φ) := by
  ext <;> simp [rotate,direction,cos_add,sin_add] <;> ring

theorem v_gauge_angular (θ : ℝ) :
    sqrt 3 * gauge alpha80 (vPath 1).trace θ = Equilateral.F (π-θ) := by
  let z := π/2-θ
  have hp : rotate (-θ) (nPlus alpha80) = direction (z-alpha80) := by
    rw [show nPlus alpha80 = direction (π/2-alpha80) by simp [nPlus,direction,cos_pi_div_two_sub,sin_pi_div_two_sub], rotate_direction]
    congr 1; unfold z; ring
  have hm : rotate (-θ) (nMinus alpha80) = direction (z+alpha80) := by
    rw [show nMinus alpha80 = direction (alpha80+π/2) by simp [nMinus,direction,cos_add,sin_add], rotate_direction]
    congr 1; unfold z; ring
  have hb : rotate (-θ) nZero = direction (z+π) := by
    rw [show nZero = direction (π/2+π) by simp [nZero,direction],rotate_direction]
    congr 1; unfold z; ring
  let x := π-θ
  have kp : k ((z-alpha80)-π/2) = k (x-d) := by
    rw [show (z-alpha80)-π/2 = (x-d)-(2:ℤ)*(6*d) by dsimp [z,x]; rw [alpha_eq,pi_eq]; push_cast; ring]
    exact k_period.sub_int_mul_eq 2
  have km : k ((z+alpha80)-π/2) = k (x+d) := by
    rw [show (z+alpha80)-π/2 = (x+d)-(1:ℤ)*(6*d) by dsimp [z,x]; rw [alpha_eq,pi_eq]; push_cast; ring]
    exact k_period.sub_int_mul_eq 1
  have kb : (z+π)-π/2=x := by dsimp [z,x]; ring
  have hz : sin (z-alpha80)+sin (z+alpha80)+2*cos alpha80*sin (z+π)=0 := by
    rw [sin_sub,sin_add,sin_add_pi]; ring
  rw [gauge,hp,hm,hb]
  change _ = Equilateral.F x
  unfold Equilateral.F
  have h₁ := equilateral_direction_support (z-alpha80)
  have h₂ := equilateral_direction_support (z+alpha80)
  have h₃ := equilateral_direction_support (z+π)
  rw [kp] at h₁
  rw [km] at h₂
  rw [kb] at h₃
  linear_combination h₁ + h₂ + 2*cos alpha80*h₃ + hz/2

theorem v_support_minimum : (∀ θ, sin alpha80 ≤ gauge alpha80 (vPath 1).trace θ) ∧
    gauge alpha80 (vPath 1).trace 0 = sin alpha80 := by
  have hp : 0 < sqrt (3:ℝ) := by positivity
  constructor
  · intro θ
    have h := (Equilateral.all_angles (π-θ)).1
    rw [← v_gauge_angular θ] at h
    exact (mul_le_mul_iff_right₀ hp).mp h
  · apply mul_left_cancel₀ hp.ne'
    rw [v_gauge_angular,sub_zero]
    exact (Equilateral.all_angles π).2.mpr ⟨1,Or.inr (Or.inl (by rw [pi_eq]; push_cast; ring))⟩

theorem critical_angles (θ : ℝ) :
    gauge alpha80 (vPath 1).trace θ = sin alpha80 ↔
    ∃ n : ℤ, θ = n*(6*d) ∨ θ = n*(6*d)+d ∨ θ = n*(6*d)-d := by
  have h := (Equilateral.all_angles (π-θ)).2
  rw [← v_gauge_angular, mul_right_inj' (by positivity : sqrt (3:ℝ) ≠ 0)] at h
  rw [h]
  constructor
  · rintro ⟨n,h|h|h⟩
    · exact ⟨1-n,Or.inr (Or.inl (by push_cast; linarith [pi_eq]))⟩
    · exact ⟨1-n,Or.inl (by push_cast; linarith [pi_eq])⟩
    · exact ⟨2-n,Or.inr (Or.inr (by push_cast; linarith [pi_eq]))⟩
  · rintro ⟨n,h|h|h⟩
    · exact ⟨1-n,Or.inr (Or.inl (by push_cast; linarith [pi_eq]))⟩
    · exact ⟨1-n,Or.inl (by push_cast; linarith [pi_eq])⟩
    · exact ⟨2-n,Or.inr (Or.inr (by push_cast; linarith [pi_eq]))⟩

theorem critical_V : Escapes alpha80 (vPath (2*cos alpha80)) ∧
    (vPath (2*cos alpha80)).length = 4*cos alpha80 := by
  have hc : 0 < cos alpha80 := by linarith [angle80_bounds.1]
  constructor
  · intro θ t ht
    have h := (interior_fit_iff alpha80_range (vPath _).trace_nonempty (vPath _).trace_compact θ).mp ⟨t,ht⟩
    rw [v_gauge_scale (show 0 ≤ 2*cos alpha80 by positivity)] at h
    linarith [mul_le_mul_of_nonneg_left (v_support_minimum.1 θ) (show 0 ≤ 2*cos alpha80 by positivity)]
  · rw [vPath_length,abs_of_nonneg (show 0 ≤ 2*cos alpha80 by positivity)]; ring


def eqVertices (a : ℝ) : Set Point := {leftVertex a, rightVertex a, topVertex a}
def equilateralHull (a : ℝ) : Set Point := convexHull ℝ (eqVertices a)

theorem equilateral_compact (a : ℝ) :
    (equilateralHull a).Nonempty ∧ IsCompact (equilateralHull a) := by
  have hn : leftVertex a ∈ eqVertices a := by simp [eqVertices]
  exact ⟨⟨_,subset_convexHull ℝ _ hn⟩,
    (show (eqVertices a).Finite by simp [eqVertices]).isCompact_convexHull ℝ⟩

theorem equilateral_gauge (a α θ : ℝ) :
    gauge α (equilateralHull a) θ = gauge α (vPath a).trace θ := by
  have hs (u : Point) : support (equilateralHull a) u = support (vPath a).trace u := by
    obtain ⟨hn,hk⟩ := equilateral_compact a
    obtain ⟨hl,ht,hr⟩ := v_vertices_in_trace a
    have hv := (support_le_iff (vPath a).trace_nonempty (vPath a).trace_compact u _).mp le_rfl
    have ht' := (support_le_iff hn hk u _).mp le_rfl
    apply le_antisymm
    · apply (support_le_iff hn hk u _).mpr
      exact convexHull_min (t := {x | dot u x ≤ support (vPath a).trace u})
        (by rintro x (rfl|rfl|rfl); exacts [hv _ hl,hv _ hr,hv _ ht])
        (convex_halfSpace_le (projection u).toLinearMap.isLinear _)
    · rw [v_support]
      apply max_le (max_le (ht' _ _) (ht' _ _)) (ht' _ _)
      all_goals apply subset_convexHull; simp [eqVertices]
  simp only [gauge,hs]

theorem maximum_equilateral_side :
    IsGreatest {a : ℝ | 0 < a ∧ ∃ θ t, FitsClosed alpha80 θ t (equilateralHull a)}
      (2*cos alpha80) := by
  have hc : 0 < cos alpha80 := by linarith [angle80_bounds.1]
  have hs : 0 < sin alpha80 := by linarith [angle80_bounds.2.2]
  constructor
  · refine ⟨by positivity, 0, ?_⟩
    have e := equilateral_compact (2*cos alpha80)
    apply (closed_fit_iff alpha80_range e.1 e.2 0).mpr
    rw [equilateral_gauge,v_gauge_scale (by positivity),v_support_minimum.2]
    linarith
  · rintro a ⟨ha,θ,t,h⟩
    have e := equilateral_compact a
    have hf := (closed_fit_iff alpha80_range e.1 e.2 θ).mp ⟨t,h⟩
    rw [equilateral_gauge,v_gauge_scale ha.le] at hf
    have hm := mul_le_mul_of_nonneg_left (v_support_minimum.1 θ) ha.le
    exact (mul_le_mul_iff_left₀ hs).mp (show a*sin alpha80 ≤ 2*cos alpha80*sin alpha80 by linarith)

theorem escape_length_upper_eighty : escapeLength alpha80 ≤ 4*cos alpha80 := by
  apply csInf_le
  · exact ⟨0,fun _ ⟨γ,_,h⟩ => h ▸ γ.length_nonneg⟩
  · exact ⟨_,critical_V.1,critical_V.2⟩

end CurvedProof
end

section
namespace CurvedProof
open Real Set Finset

theorem direction_unit (θ : ℝ) : euclideanNorm (direction θ) = 1 := by
  simp [euclideanNorm,direction,cos_sq_add_sin_sq]

theorem two_visits (p : Polygon) (i j : Fin (p.n+1)) (u : Point) (hu : euclideanNorm u ≤ 1) :
    dot u (p.vertex i)-dot u (p.vertex j) ≤ p.length := by
  let ix : Fin 2 → Fin (p.n+1) := ![i,j]
  let q : Fin 2 → Point := ![u,-u]
  have hb : ∑ k, q k = 0 := by simp [Fin.sum_univ_two,q]
  have hp (k : ℕ) (_ : k < p.n) : euclideanNorm (∑ z, if (ix z).val ≤ k then q z else 0) ≤ 1 := by
    rw [Fin.sum_univ_two]
    by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k <;> simp [ix,q,hi,hj,euclideanNorm] at *
    all_goals exact hu
  have h := labeled_projection_bound p ix q 1 hb hp
  simp [Fin.sum_univ_two,ix,q,dot] at h
  dsimp [dot]; linarith only [h]

private theorem polar_point (x : Point) : ∃ β r : ℝ, x = r • direction β := by
  let z : ℂ := ⟨x.1,x.2⟩
  exact ⟨z.arg,‖z‖, Prod.ext (Complex.norm_mul_cos_arg z).symm (Complex.norm_mul_sin_arg z).symm⟩

private theorem rotated_line (p : Polygon) (hp : p.collinear) :
    ∃ a : Point, ∃ β : ℝ, ∃ t : Fin (p.n+1) → ℝ, ∀ i, p.vertex i = a + t i • direction β := by
  obtain ⟨a,b,h⟩ := hp
  choose t _ _ he using h
  obtain ⟨β,r,hβ⟩ := polar_point (b-a)
  refine ⟨a,β,fun i => t i*r,?_⟩
  intro i
  rw [he i, mul_smul,← hβ,smul_sub,sub_smul,one_smul]
  abel

theorem segment_bound {α : ℝ} (hα : 0 < α ∧ α < π/2) (p : Polygon) (hp : p.collinear) :
    ∃ θ, gauge α p.vertices θ ≤ 2*sin α*cos α*p.length := by
  obtain ⟨a,β,t,hline⟩ := rotated_line p hp
  let θ := α-β
  let v := rotate θ a
  have hθ : rotate θ (direction β) = direction α := by rw [rotate_direction]; congr 1; dsimp [θ]; ring
  have hrot (i) : rotate θ (p.vertex i) = v + t i • direction α := by
    rw [hline,← hθ]
    ext <;> simp [v,rotate] <;> ring
  have hread (i) (u : Point) : dot (rotate (-θ) u) (p.vertex i) =
      dot u v+t i*dot u (direction α) := by
    rw [← dot_rotate,hrot]; simp [dot]; ring
  have hproj (i) : dot (direction β) (p.vertex i) = dot (direction β) a + t i := by
    rw [hline]
    simp [dot,direction]
    linear_combination t i*(cos_sq_add_sin_sq β)
  have hn : p.vertices.Nonempty := ⟨_,⟨0,rfl⟩⟩
  have hc : IsCompact p.vertices := (Set.finite_range _).isCompact
  obtain ⟨_,⟨i,rfl⟩,h₁,_⟩ := support_attained hn hc (rotate (-θ) (nPlus α))
  obtain ⟨_,⟨j,rfl⟩,h₂,_⟩ := support_attained hn hc (rotate (-θ) (nMinus α))
  obtain ⟨_,⟨k,rfl⟩,h₃,_⟩ := support_attained hn hc (rotate (-θ) nZero)
  have hdist := two_visits p i k (direction β) (direction_unit β).le
  rw [hproj,hproj] at hdist
  have hlen : t i-t k ≤ p.length := by linarith
  obtain ⟨hs,hcos⟩ := sin_cos_pos hα
  refine ⟨θ,?_⟩
  rw [gauge,h₁,h₂,h₃,hread,hread,hread]
  simp [dot,direction,nPlus,nMinus,nZero]
  linarith only [mul_le_mul_of_nonneg_left hlen (show 0 ≤ 2*sin α*cos α by positivity)]

end CurvedProof
end

section


namespace CurvedProof
open Set

theorem shortcut_length (p : Polygon) {m : ℕ} (pick : Fin (m+1) → Fin (p.n+1))
    (hpick : Monotone pick) : (Polygon.mk m (p.vertex ∘ pick)).length ≤ p.length := by
  let v (i : ℕ) := p.vertex ⟨min i p.n,by have := min_le_right i p.n; omega⟩
  let w (i : ℕ) := euclideanDist (v (i+1)) (v i)
  let cost (k : ℕ) := ∑ i ∈ Finset.range k, w i
  have hv (i : Fin (p.n+1)) : v i.val = p.vertex i := by
    change p.vertex _ = p.vertex i
    congr 1
    exact Fin.ext (min_eq_left (by omega))
  have hw (i : ℕ) : 0 ≤ w i := euclideanNorm_nonneg _
  have cm : Monotone cost := by
    apply monotone_nat_of_le_succ
    intro i
    dsimp only [cost]
    rw [Finset.sum_range_succ]
    linarith only [hw i]
  have hdist (a b : ℕ) (h : a ≤ b) : euclideanDist (v b) (v a) ≤ cost b-cost a := by
    induction b, h using Nat.le_induction with
    | base => simp
    | succ b _ ih =>
      have h := euclideanDist_triangle (v (b+1)) (v b) (v a)
      change euclideanDist (v (b+1)) (v a) ≤ w b+euclideanDist (v b) (v a) at h
      have hc : cost (b+1)=cost b+w b := Finset.sum_range_succ ..
      linarith
  let τ (i : Fin (m+1)) := cost (pick i).val
  have step (i : Fin m) : euclideanDist (p.vertex (pick i.succ)) (p.vertex (pick i.castSucc)) ≤
      τ i.succ - τ i.castSucc := by
    simpa only [τ,hv] using hdist (pick i.castSucc).val (pick i.succ).val
      (hpick (Fin.castSucc_le_succ i))
  have endcost : p.length = cost p.n := by
    unfold Polygon.length cost
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    exact (congrArg₂ euclideanDist (hv i.succ) (hv i.castSucc)).symm
  calc
    _ ≤ ∑ i : Fin m, (τ i.succ - τ i.castSucc) := Finset.sum_le_sum fun i _ => step i
    _ = τ (Fin.last m)-τ 0 := by
      rw [Finset.sum_sub_distrib]
      linarith only [Fin.sum_univ_succ τ,Fin.sum_univ_castSucc τ]
    _ ≤ cost p.n := by
      have h₁ := cm (show (pick (Fin.last m)).val ≤ p.n by omega)
      have h₂ := cm (Nat.zero_le (pick 0).val)
      have h₀ : cost 0=0 := Finset.sum_range_zero ..
      dsimp only [τ]
      linarith
    _ = _ := endcost.symm

theorem shortest_extreme_visit (p : Polygon) :
    ∃ q : Polygon, IsShortestVertexVisit q ∧ q.length ≤ p.length ∧
      q.vertices = (convexHull ℝ p.vertices).extremePoints ℝ ∧
      convexHull ℝ q.vertices = convexHull ℝ p.vertices := by
  classical
  let K := convexHull ℝ p.vertices
  let E := K.extremePoints ℝ
  have Kconv : Convex ℝ K := convex_convexHull .. 
  have F : p.vertices.Finite := finite_range _
  have Esub : E ⊆ p.vertices := extremePoints_convexHull_subset
  have FE := F.subset Esub
  have Egen : convexHull ℝ E = K := (FE.isCompact_convexHull ℝ).isClosed.closure_eq.symm.trans
    (closure_convexHull_extremePoints (F.isCompact_convexHull ℝ) Kconv)
  have hnE : E.Nonempty := (convexHull_nonempty_iff (𝕜 := ℝ)).mp
    (Egen.symm ▸ ⟨_,subset_convexHull ℝ _ (show p.vertex 0 ∈ p.vertices from ⟨0,rfl⟩)⟩)
  let pick (x : E) := (Esub x.2).choose
  have hp (x : E) : p.vertex (pick x) = x := (Esub x.2).choose_spec
  let _ := FE.fintype
  let times : Finset (Fin (p.n+1)) := Finset.univ.image pick
  have times_nonempty : times.Nonempty := by
    obtain ⟨x,hx⟩ := hnE
    exact ⟨_,Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩⟩
  let m := times.card-1
  have card : times.card=m+1 := by dsimp [m]; have := Finset.card_pos.mpr times_nonempty; omega
  let ix := times.orderEmbOfFin card
  have hr : range ix = (times : Set _) := times.range_orderEmbOfFin card
  let q := Polygon.mk m (p.vertex ∘ ix)
  have hq (i : Fin (m+1)) : ∃ x : E, pick x=ix i := by
    have hi : ix i ∈ times := by
      change ix i ∈ (times : Set _)
      rw [← hr]
      exact ⟨i,rfl⟩
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp hi
    exact ⟨x,he⟩
  have hqR : q.vertices = E := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨y,hy⟩ := hq i
      change p.vertex (ix i) ∈ E
      rw [← hy,hp]
      exact y.2
    · intro hx
      let y : E := ⟨x,hx⟩
      have hi : pick y ∈ times := Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩
      obtain ⟨i,he⟩ := (show pick y ∈ range ix by rw [hr]; exact hi)
      exact ⟨i,show p.vertex (ix i)=x from he ▸ hp y⟩
  have hqi : Function.Injective q.vertex := by
    intro i j eq
    obtain ⟨x,hx⟩ := hq i
    obtain ⟨y,hy⟩ := hq j
    change p.vertex (ix i) = p.vertex (ix j) at eq
    rw [← hx,← hy,hp,hp] at eq
    exact ix.injective (hx.symm.trans ((congrArg pick (Subtype.ext eq)).trans hy))
  have hci : ConvexIndependent ℝ q.vertex := hqi.convexIndependent_iff_set.mp (by
    change ConvexIndependent ℝ ((↑) : q.vertices → Point)
    rw [hqR]
    exact Kconv.convexIndependent_extremePoints)
  have hlen : q.length ≤ p.length := shortcut_length p ix ix.monotone
  obtain ⟨σ,_,hσ⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Fin (q.n+1)) => (q.permute σ).length) Finset.univ_nonempty
  have hσ' := hci.comp_embedding σ.toEmbedding
  have permV : (q.permute σ).vertices=q.vertices := σ.surjective.range_comp q.vertex
  refine ⟨q.permute σ,⟨hσ'.injective,?_,?_⟩,?_,permV.trans hqR,?_⟩
  · intro i hi
    exact (hσ'.mem_convexHull_iff {j | j ≠ i} i).mp hi rfl
  · intro ρ
    exact hσ (ρ.trans σ) (Finset.mem_univ _)
  · exact (hσ (Equiv.refl _) (Finset.mem_univ _)).trans hlen
  · rw [permV,hqR,Egen]
end CurvedProof
end

section
namespace CurvedProof
open Set Real

def determinant (u v : Point) := u.1*v.2-u.2*v.1

theorem strict_triangle {u v : Point} (h : determinant u v ≠ 0) :
    euclideanNorm (u+v) < euclideanNorm u + euclideanNorm v := by
  have gram : (euclideanNorm u*euclideanNorm v)^2 - (dot u v)^2 = (determinant u v)^2 := by
    rw [mul_pow,norm_sq,norm_sq]; dsimp [dot,determinant]; ring
  have pos := sq_pos_of_ne_zero h
  have hdot : dot u v < euclideanNorm u*euclideanNorm v := by
    apply (le_abs_self _).trans_lt
    apply (sq_lt_sq₀ (abs_nonneg _) (mul_nonneg (euclideanNorm_nonneg _) (euclideanNorm_nonneg _))).mp
    rw [sq_abs]; linarith only [gram,pos]
  apply (sq_lt_sq₀ (euclideanNorm_nonneg _) (add_nonneg (euclideanNorm_nonneg _) (euclideanNorm_nonneg _))).mp
  rw [norm_sq,add_sq,norm_sq,norm_sq]
  dsimp [dot] at *
  linarith only [hdot]

def ProperCrossing (a b c d : Point) : Prop :=
  determinant (b-a) (d-c) ≠ 0 ∧ ∃ u ∈ Ioo (0:ℝ) 1, ∃ v ∈ Ioo (0:ℝ) 1,
    a+u • (b-a) = c+v • (d-c)

theorem crossing_shorter {a b c d : Point} (h : ProperCrossing a b c d) :
    euclideanDist c a+euclideanDist d b < euclideanDist b a+euclideanDist d c := by
  obtain ⟨hd,u,hu,v,hv,he⟩ := h
  let U := b-a
  let V := d-c
  have N (k : ℝ) (x : Point) : euclideanNorm (k • x) = |k| * euclideanNorm x := by
    unfold euclideanNorm
    change sqrt ((k*x.1)^2+(k*x.2)^2)=_
    rw [show (k*x.1)^2+(k*x.2)^2=k^2*(x.1^2+x.2^2) by ring,sqrt_mul (sq_nonneg k),sqrt_sq_eq_abs]
  have h₁ : c-a = u • U + (-v) • V := by
    dsimp [U,V]; rw [neg_smul,← sub_eq_add_neg]
    exact sub_eq_sub_iff_add_eq_add.mpr (by abel_nf at he ⊢; exact he.symm)
  have h₂ : d-b = (1-v) • V + (-(1-u)) • U := by
    dsimp [U,V]
    simp only [neg_smul,sub_smul,one_smul]
    linear_combination (norm := abel) -he
  have hdet : determinant (u • U) ((-v) • V) ≠ 0 := by
    rw [show determinant (u • U) ((-v) • V)=(-u*v)*determinant U V by simp [determinant]; ring]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hu.1.ne') hv.1.ne') hd
  have st := strict_triangle hdet
  have tr := euclideanNorm_triangle ((1-v) • V) ((-(1-u)) • U)
  rw [N,N,abs_of_pos hu.1,abs_neg,abs_of_pos hv.1] at st
  rw [N,N,abs_of_nonneg (sub_nonneg.mpr hv.2.le),abs_neg,abs_of_nonneg (sub_nonneg.mpr hu.2.le)] at tr
  change euclideanNorm (c-a)+euclideanNorm (d-b)<euclideanNorm U+euclideanNorm V
  rw [h₁,h₂]
  linarith only [st,tr]

def reverseBlock {n : ℕ} (l r : ℕ) (hr : r<n) : Equiv.Perm (Fin n) :=
  let f (i : Fin n) : Fin n := ⟨if l ≤ i.val ∧ i.val ≤ r then r-(i.val-l) else i.val,
    by split <;> omega⟩
  let inv (i : Fin n) : f (f i) = i := by
    apply Fin.ext
    dsimp only [f]
    split_ifs <;> omega
  ⟨f,f,inv,inv⟩

private theorem rev_val {n : ℕ} (l r : ℕ) (hr : r<n) (i : Fin n) :
    (reverseBlock l r hr i).val = if l ≤ i.val ∧ i.val ≤ r then r-(i.val-l) else i.val := rfl

theorem shortest_two_edges (p : Polygon) (h : IsShortestVertexVisit p)
    (a b : Fin p.n) (hab : a.val+1 < b.val) :
    euclideanDist (p.vertex a.succ) (p.vertex a.castSucc) +
      euclideanDist (p.vertex b.succ) (p.vertex b.castSucc) ≤
    euclideanDist (p.vertex b.castSucc) (p.vertex a.castSucc) +
      euclideanDist (p.vertex b.succ) (p.vertex a.succ) := by
  classical
  let σ := reverseBlock (a.val+1) b.val (show b.val<p.n+1 by omega)
  let τ := reverseBlock (a.val+1) (b.val-1) (show b.val-1<p.n by omega)
  let edge (i : Fin p.n) := euclideanDist (p.vertex i.succ) (p.vertex i.castSucc)
  let after (i : Fin p.n) := euclideanDist (p.vertex (σ i.succ)) (p.vertex (σ i.castSucc))
  let ac := euclideanDist (p.vertex b.castSucc) (p.vertex a.castSucc)
  let bd := euclideanDist (p.vertex b.succ) (p.vertex a.succ)
  have hσ (i : Fin (p.n+1)) : (σ i).val=if a.val+1 ≤ i.val ∧ i.val ≤ b.val then b.val-(i.val-(a.val+1)) else i.val := rfl
  have hτ (i : Fin p.n) : (τ i).val=if a.val+1 ≤ i.val ∧ i.val ≤ b.val-1 then b.val-1-(i.val-(a.val+1)) else i.val := rfl
  have ab : a ≠ b := by intro e; subst b; omega
  have cut (i : Fin p.n) : after i+(if i=a then edge a else 0)+(if i=b then edge b else 0)=
      edge (τ i)+(if i=a then ac else 0)+(if i=b then bd else 0) := by
    have ix (x y : Fin (p.n+1)) (hx : x.val=y.val) : x=y := Fin.ext hx
    have aa (i : Fin p.n) : (i.castSucc).val=i.val := rfl
    have bb (i : Fin p.n) : (i.succ).val=i.val+1 := rfl
    by_cases ia : i=a
    · subst i
      have A : σ a.castSucc=a.castSucc := ix _ _ (by simp only [hσ,aa]; split_ifs <;> omega)
      have B : σ a.succ=b.castSucc := ix _ _ (by simp only [hσ,aa,bb]; split_ifs <;> omega)
      have t : τ a=a := Fin.ext (by rw [hτ]; split_ifs <;> omega)
      simp [after,A,B,ac,t,ab,add_comm]
    by_cases ib : i=b
    · subst i
      have A : σ b.castSucc=a.succ := ix _ _ (by simp only [hσ,aa,bb]; split_ifs <;> omega)
      have B : σ b.succ=b.succ := ix _ _ (by simp only [hσ,bb]; split_ifs <;> omega)
      have t : τ b=b := Fin.ext (by rw [hτ]; split_ifs <;> omega)
      simp [after,A,B,bd,t,ab.symm,add_comm]
    have nia : i.val ≠ a.val := fun hh => ia (Fin.ext hh)
    have nib : i.val ≠ b.val := fun hh => ib (Fin.ext hh)
    simp only [ia,ib,ite_false,add_zero]
    by_cases inside : a.val < i.val ∧ i.val < b.val
    · have A : σ i.castSucc=(τ i).succ := ix _ _ (by simp only [hσ,aa,bb,hτ]; split_ifs <;> omega)
      have B : σ i.succ=(τ i).castSucc := ix _ _ (by simp only [hσ,aa,bb,hτ]; split_ifs <;> omega)
      dsimp only [after,edge]
      rw [A,B,chord_symmetric]
    · have A : σ i.castSucc=(τ i).castSucc := ix _ _ (by simp only [hσ,aa,hτ]; split_ifs <;> omega)
      have B : σ i.succ=(τ i).succ := ix _ _ (by simp only [hσ,bb,hτ]; split_ifs <;> omega)
      dsimp only [after,edge]
      rw [A,B]
  have tot := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => cut i)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at tot
  have perm : ∑ i, edge (τ i) = ∑ i, edge i := Equiv.sum_comp τ edge
  have small := h.2.2 σ
  change ∑ i, edge i ≤ ∑ i, after i at small
  change edge a+edge b ≤ ac+bd
  linarith only [tot,perm,small]

theorem shortest_no_proper_crossing (p : Polygon) (h : IsShortestVertexVisit p)
    (a b : Fin p.n) (hab : a.val+1 < b.val) :
    ¬ ProperCrossing (p.vertex a.castSucc) (p.vertex a.succ)
        (p.vertex b.castSucc) (p.vertex b.succ) :=
  fun hx => (shortest_two_edges p h a b hab).not_gt (crossing_shorter hx)
end CurvedProof
end

section


namespace CurvedProof
open Set

private def others (p : Polygon) (i : Fin (p.n+1)) :=
  convexHull ℝ (p.vertex '' {k | k ≠ i})

private theorem other_mem (p : Polygon) {i j : Fin (p.n+1)} (h : j ≠ i) : p.vertex j ∈ others p i :=
  subset_convexHull ℝ _ ⟨j,h,rfl⟩

private theorem combine {K : Set Point} (hK : Convex ℝ K) {x y : Point} (hx : x ∈ K) (hy : y ∈ K)
    {u : ℝ} (hu : u ∈ Icc 0 1) : x+u • (y-x) ∈ K := by
  apply hK.segment_subset hx hy
  rw [segment_eq_image']
  exact ⟨u,hu,rfl⟩

private theorem line_parameter {u v : Point} (hu : u ≠ 0) (h : determinant u v = 0) :
    ∃ k : ℝ, v=k • u := by
  dsimp [determinant] at h
  by_cases hx : u.1=0
  · have hy : u.2 ≠ 0 := by intro e; exact hu (Prod.ext hx e)
    have hv : v.1=0 := by rw [hx] at h; rcases mul_eq_zero.mp (by linarith : u.2*v.1=0) with e|e; exacts [False.elim (hy e),e]
    exact ⟨v.2/u.2,Prod.ext (by simp [hx,hv]) (by change _=v.2/u.2*u.2; field_simp)⟩
  · exact ⟨v.1/u.1,Prod.ext (by change _=v.1/u.1*u.1; field_simp)
      (by change _=v.1/u.1*u.2; field_simp; linarith only [h])⟩

private theorem between_extremes (p : Polygon) (he : IsShortestVertexVisit p)
    {i j : Fin (p.n+1)} (hne : i ≠ j) {x : Point} (hi : x ∈ others p i) (hj : x ∈ others p j)
    {u : ℝ} (hu : x=p.vertex i+u • (p.vertex j-p.vertex i)) : u ∈ Ioo 0 1 := by
  let a := p.vertex i
  let b := p.vertex j
  change x=a+u • (b-a) at hu
  constructor
  · by_contra! h
    have hp : 0 < 1-u := by linarith
    have hc := combine (convex_convexHull ℝ _) (other_mem p hne.symm) hi
      (u := 1/(1-u)) ⟨by positivity,(div_le_one hp).mpr (by linarith)⟩
    have hlin : b+(1/(1-u)) • (x-b)=a := by
      rw [hu]; ext <;> simp <;> field_simp [hp.ne'] <;> ring
    apply he.2.1 i
    change a ∈ others p i
    rw [← hlin]
    exact hc
  · by_contra! h
    have hp : 0 < u := by linarith
    have hc := combine (convex_convexHull ℝ _) (other_mem p hne) hj
      (u := 1/u) ⟨by positivity,(div_le_one hp).mpr h⟩
    have hlin : a+(1/u) • (x-a)=b := by
      rw [hu]; ext <;> simp <;> field_simp [hp.ne'] <;> ring
    apply he.2.1 j
    change b ∈ others p j
    rw [← hlin]
    exact hc

theorem extreme_triple_determinant (p : Polygon) (he : IsShortestVertexVisit p)
    {i j k : Fin (p.n+1)} (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) :
    determinant (p.vertex j-p.vertex i) (p.vertex k-p.vertex i) ≠ 0 := by
  intro h
  obtain ⟨u,hu⟩ := line_parameter (sub_ne_zero.mpr (he.1.ne ij.symm)) h
  have hv : p.vertex k=p.vertex i+u • (p.vertex j-p.vertex i) := by rw [← hu]; abel
  have ht := between_extremes p he ij (other_mem p ki) (other_mem p kj) hv
  exact he.2.1 k (hv ▸ combine (convex_convexHull ℝ _) (other_mem p ki.symm) (other_mem p kj.symm)
    ⟨ht.1.le,ht.2.le⟩)

private theorem opposite_root {a b : ℝ} (h : a*b<0) :
    ∃ v ∈ Ioo (0:ℝ) 1, (1-v)*a+v*b=0 := by
  rcases mul_neg_iff.mp h with ⟨ha,hb⟩|⟨ha,hb⟩
  · have hd : 0 < a-b := by linarith
    exact ⟨a/(a-b),⟨div_pos ha hd,(div_lt_one hd).mpr (by linarith)⟩,by field_simp; ring⟩
  · have hd : 0 < b-a := by linarith
    exact ⟨(-a)/(b-a),⟨div_pos (by linarith) hd,(div_lt_one hd).mpr (by linarith)⟩,by field_simp; ring⟩

theorem opposite_cross (p : Polygon) (he : IsShortestVertexVisit p)
    {i j k l : Fin (p.n+1)} (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j)
    (h : determinant (p.vertex j-p.vertex i) (p.vertex k-p.vertex i) *
      determinant (p.vertex j-p.vertex i) (p.vertex l-p.vertex i)<0) :
    ProperCrossing (p.vertex i) (p.vertex j) (p.vertex k) (p.vertex l) := by
  let a := p.vertex i
  let b := p.vertex j
  let c := p.vertex k
  let d := p.vertex l
  let sa := determinant (b-a) (c-a)
  let sb := determinant (b-a) (d-a)
  change sa*sb<0 at h
  obtain ⟨v,hv,root⟩ := opposite_root h
  let x := c+v • (d-c)
  have zero : determinant (b-a) (x-a)=0 := by
    convert root using 1
    dsimp [x,sa,sb,determinant]; ring
  obtain ⟨u,hu⟩ := line_parameter (sub_ne_zero.mpr (he.1.ne ij.symm)) zero
  have hux : x=a+u • (b-a) := by rw [← hu]; abel
  have hxi := combine (convex_convexHull ℝ _) (other_mem p ki) (other_mem p li) ⟨hv.1.le,hv.2.le⟩
  have hxj := combine (convex_convexHull ℝ _) (other_mem p kj) (other_mem p lj) ⟨hv.1.le,hv.2.le⟩
  have hb : determinant (b-a) (d-c)=sb-sa := by dsimp [sa,sb,determinant]; ring
  have ss : sb-sa ≠ 0 := by intro hh; rw [sub_eq_zero.mp hh] at h; nlinarith only [h,sq_nonneg sa]
  exact ⟨hb ▸ ss,u,between_extremes p he ij hxi hxj hux,v,hv,hux.symm⟩

def edgeSide (p : Polygon) (i : Fin p.n) (j : Fin (p.n+1)) : ℝ :=
  determinant (p.vertex i.succ-p.vertex i.castSucc) (p.vertex j-p.vertex i.castSucc)

private theorem consecutive_sides (p : Polygon) (he : IsShortestVertexVisit p)
    (i k : Fin p.n) (hik : i.val+1 < k.val) :
    (0<edgeSide p i k.castSucc ↔ 0<edgeSide p i k.succ) := by
  have ij : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
  have ki : k.castSucc ≠ i.castSucc := by intro h; have := congrArg Fin.val h; simp at this; omega
  have kj : k.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this; omega
  have li : k.succ ≠ i.castSucc := by intro h; have := congrArg Fin.val h; simp at this; omega
  have lj : k.succ ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this; omega
  have hs : edgeSide p i k.castSucc ≠ 0 := extreme_triple_determinant p he ij ki kj
  have ht : edgeSide p i k.succ ≠ 0 := extreme_triple_determinant p he ij li lj
  have hpos : 0 ≤ edgeSide p i k.castSucc*edgeSide p i k.succ := by
    by_contra! h
    exact shortest_no_proper_crossing p he i k hik (opposite_cross p he ij ki kj li lj h)
  rcases mul_nonneg_iff.mp hpos with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact iff_of_true (lt_of_le_of_ne h1 hs.symm) (lt_of_le_of_ne h2 ht.symm)
  · exact iff_of_false (not_lt.mpr h1) (not_lt.mpr h2)

theorem edge_supports_remaining (p : Polygon) (he : IsShortestVertexVisit p)
    (i : Fin p.n) (j k : Fin (p.n+1)) (hj : i.val+1<j.val) (hk : i.val+1<k.val) :
    (0<edgeSide p i j ↔ 0<edgeSide p i k) := by
  have forward (a b : Fin (p.n+1)) (h₁ : i.val+1<a.val) (h₂ : a.val≤b.val) :
      (0<edgeSide p i a ↔ 0<edgeSide p i b) := by
    let side (n : ℕ) := edgeSide p i ⟨min n p.n,by have := min_le_right n p.n; omega⟩
    have eq (x : Fin (p.n+1)) : side x.val = edgeSide p i x := by
      dsimp [side]; congr 1; exact Fin.ext (min_eq_left (by omega))
    have chain (n : ℕ) (hn : a.val ≤ n) : n ≤ p.n → (0<side a.val ↔ 0<side n) := by
      induction n, hn using Nat.le_induction with
      | base => intro; rfl
      | succ n hn ih =>
        intro he'
        let l : Fin p.n := ⟨n,by omega⟩
        have hc := consecutive_sides p he i l (by dsimp [l]; omega)
        rw [← eq l.castSucc,← eq l.succ] at hc
        exact (ih (by omega)).trans hc
    simpa only [eq] using chain b.val h₂ (by omega)
  rcases le_total j.val k.val with h|h
  · exact forward j k hj h
  · exact (forward k j hk h).symm

end CurvedProof
end

section
namespace CurvedProof
open Set

theorem ProperCrossing.swap {a b c d : Point} (h : ProperCrossing a b c d) : ProperCrossing c d a b := by
  obtain ⟨hn,u,hu,v,hv,he⟩ := h
  have neg : determinant (d-c) (b-a) = -determinant (b-a) (d-c) := by dsimp [determinant]; ring
  exact ⟨neg ▸ neg_ne_zero.mpr hn,v,hv,u,hu,he.symm⟩

theorem ProperCrossing.opposite {a b c d : Point} (h : ProperCrossing a b c d) :
    determinant (b-a) (c-a)*determinant (b-a) (d-a)<0 := by
  obtain ⟨hn,u,hu,v,hv,he⟩ := h
  let w := determinant (b-a) (d-c)
  have id₁ : determinant (b-a) (c-a) = -v*w := by
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp [w,determinant] at *
    grobner
  have id₂ : determinant (b-a) (d-a)=(1-v)*w := by
    calc
      _ = determinant (b-a) (c-a)+w := by dsimp [w,determinant]; ring
      _ = _ := by rw [id₁]; ring
  rw [id₁,id₂,show -v*w*((1-v)*w)= -(v*(1-v)*w^2) by ring]
  exact neg_neg_of_pos (mul_pos (mul_pos hv.1 (sub_pos.mpr hv.2)) (sq_pos_of_ne_zero hn))

def sideOf (p : Polygon) (a b i : Fin (p.n+1)) := determinant (p.vertex b-p.vertex a) (p.vertex i-p.vertex a)

private theorem opposite_of_different {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : ¬ (0<x ↔ 0<y)) : x*y<0 := by
  rcases lt_or_gt_of_ne hx with h|h <;> rcases lt_or_gt_of_ne hy with h'|h'
  · exact False.elim (hd (iff_of_false (not_lt.mpr h.le) (not_lt.mpr h'.le)))
  · exact mul_neg_of_neg_of_pos h h'
  · exact mul_neg_of_pos_of_neg h h'
  · exact False.elim (hd (iff_of_true h h'))

theorem prefix_side (p : Polygon) (he : IsShortestVertexVisit p) (r s : Fin (p.n+1)) (rs : r≠s)
    (i j : Fin (p.n+1)) (hir : i.val<r.val) (his : i.val<s.val)
    (hjr : j.val<r.val) (hjs : j.val<s.val) :
    (0<sideOf p r s i ↔ 0<sideOf p r s j) := by
  have next (k : Fin p.n) (kr : k.val+1<r.val) (ks : k.val+1<s.val) :
      (0<sideOf p r s k.castSucc ↔ 0<sideOf p r s k.succ) := by
    have ki : k.castSucc ≠ r := by intro e; have := congrArg Fin.val e; simp only [Fin.val_castSucc] at this; omega
    have kj : k.castSucc ≠ s := by intro e; have := congrArg Fin.val e; simp only [Fin.val_castSucc] at this; omega
    have li : k.succ ≠ r := by intro e; have := congrArg Fin.val e; simp only [Fin.val_succ] at this; omega
    have lj : k.succ ≠ s := by intro e; have := congrArg Fin.val e; simp only [Fin.val_succ] at this; omega
    by_contra hd
    have neg := opposite_of_different (extreme_triple_determinant p he rs ki kj)
      (extreme_triple_determinant p he rs li lj) hd
    have h := (opposite_cross p he rs ki kj li lj neg).swap.opposite
    change edgeSide p k r*edgeSide p k s<0 at h
    have co := edge_supports_remaining p he k r s kr ks
    rcases mul_neg_iff.mp h with ⟨x,y⟩|⟨x,y⟩
    · exact y.not_gt (co.mp x)
    · exact x.not_gt (co.mpr y)
  let f (n : ℕ) := sideOf p r s ⟨min n p.n,by have := min_le_right n p.n; omega⟩
  have fe (k : Fin (p.n+1)) : f k.val=sideOf p r s k := by
    dsimp [f]; congr 1; exact Fin.ext (min_eq_left (by omega))
  have chain (n : ℕ) : n<r.val → n<s.val → (0<f 0 ↔ 0<f n) := by
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro hr hs
      let k : Fin p.n := ⟨n,by omega⟩
      have h := next k hr hs
      rw [← fe k.castSucc,← fe k.succ] at h
      exact (ih (by omega) (by omega)).trans h
  have hh := (chain i.val hir his).symm.trans (chain j.val hjr hjs)
  simpa only [fe] using hh

theorem separated_chords (p : Polygon) (he : IsShortestVertexVisit p)
    (i j r s : Fin (p.n+1)) (ij : i≠j) (rs : r≠s)
    (hir : i<r) (his : i<s) (hjr : j<r) (hjs : j<s) :
    (0<sideOf p i j r ↔ 0<sideOf p i j s) := by
  by_contra hd
  have hn := opposite_of_different (extreme_triple_determinant p he ij (ne_of_gt hir) (ne_of_gt hjr))
    (extreme_triple_determinant p he ij (ne_of_gt his) (ne_of_gt hjs)) hd
  have h := (opposite_cross p he ij (ne_of_gt hir) (ne_of_gt hjr) (ne_of_gt his) (ne_of_gt hjs) hn).swap.opposite
  change sideOf p r s i*sideOf p r s j<0 at h
  have co := prefix_side p he r s rs i j hir his hjr hjs
  rcases mul_neg_iff.mp h with ⟨x,y⟩|⟨x,y⟩
  · exact y.not_gt (co.mp x)
  · exact x.not_gt (co.mpr y)
end CurvedProof
end

section
namespace CurvedProof
open Set

def perpendicular (x : Point) : Point := (-x.2,x.1)

theorem perpendicular_dot (u v : Point) : dot (perpendicular u) v=determinant u v := by
  dsimp [dot,perpendicular,determinant]; ring

theorem dot_sub (u x y : Point) : dot u (x-y)=dot u x-dot u y := by dsimp [dot]; ring

theorem vertex_exposed (p : Polygon) (he : IsShortestVertexVisit p) (z : Fin (p.n+1)) :
    ∃ n : Point, ∀ i, i ≠ z → dot n (p.vertex z)<dot n (p.vertex i) := by
  let A := p.vertex '' {i | i≠z}
  have hA : A.Finite := (Set.toFinite _).image p.vertex
  obtain ⟨f,t,hz,ho⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ A)
    (hA.isCompact_convexHull ℝ).isClosed (he.2.1 z)
  let n : Point := (f (1,0),f (0,1))
  have rep (x : Point) : f x=dot n x := by
    have eq : x=x.1 • ((1,0):Point)+x.2 • ((0,1):Point) := by ext <;> simp
    conv_lhs => rw [eq,map_add,map_smul,map_smul]
    change x.1*f (1,0)+x.2*f (0,1)=_
    dsimp [dot,n]; ring
  refine ⟨n, fun i hi => ?_⟩
  rw [← rep,← rep]
  exact hz.trans (ho _ (subset_convexHull ℝ A ⟨i,hi,rfl⟩))

def projectedSlope (n v : Point) := determinant n v/dot n v

theorem projectedSlope_le {n v w : Point} (hv : 0<dot n v) (hw : 0<dot n w) :
    projectedSlope n v ≤ projectedSlope n w ↔ 0 ≤ determinant v w := by
  have hn : n.1≠0 ∨ n.2≠0 := by
    by_contra! h
    simp [dot,h.1,h.2] at hv
  have hp : 0<n.1^2+n.2^2 := by
    rcases hn with h|h
    · linarith only [sq_pos_of_ne_zero h,sq_nonneg n.2]
    · linarith only [sq_pos_of_ne_zero h,sq_nonneg n.1]
  have eq : determinant n w*dot n v-determinant n v*dot n w=
      (n.1^2+n.2^2)*determinant v w := by dsimp [determinant,dot]; ring
  unfold projectedSlope
  rw [div_le_div_iff₀ hv hw,← sub_nonneg,eq]
  exact mul_nonneg_iff_of_pos_left hp

theorem prefix_separating_direction (p : Polygon) (he : IsShortestVertexVisit p)
    (k : ℕ) (h₀ : 0<k) (hk : k≤p.n) :
    ∃ n : Point, ∀ i j : Fin (p.n+1), i.val<k → k≤j.val → dot n (p.vertex i)<dot n (p.vertex j) := by
  classical
  let z : Fin (p.n+1) := ⟨k,by omega⟩
  let B : Finset (Fin (p.n+1)) := Finset.univ.filter (fun i => i.val<k)
  have Bmem (i : Fin (p.n+1)) : i ∈ B ↔ i.val<k := by simp [B]
  have Bne : B.Nonempty := ⟨0,(Bmem 0).mpr h₀⟩
  obtain ⟨n,hn⟩ := vertex_exposed p he z
  let V (i : Fin (p.n+1)) := p.vertex i-p.vertex z
  have pos (i : Fin (p.n+1)) (hi : i∈B) : 0<dot n (V i) := by
    dsimp only [V]
    rw [dot_sub]
    have h := (Bmem i).mp hi
    exact sub_pos.mpr (hn i (by intro eq; subst i; exact (lt_irrefl k) h))
  obtain ⟨a,ha,amin⟩ := B.exists_min_image (fun i => projectedSlope n (V i)) Bne
  have az : a.val<z.val := (Bmem a).mp ha
  let H := B.erase a
  by_cases hH : H.Nonempty
  · let m := perpendicular (V a)
    let U (i : Fin (p.n+1)) := p.vertex i-p.vertex a
    have mpos (i : Fin (p.n+1)) (hi : i∈H) : 0<dot m (U i) := by
      obtain ⟨ia,ib⟩ := Finset.mem_erase.mp hi
      have iz : i.val<z.val := (Bmem i).mp ib
      have hdet := (projectedSlope_le (pos a ha) (pos i ib)).mp (amin i ib)
      have dne := extreme_triple_determinant p he (ne_of_gt az) (ne_of_lt iz) ia
      have id : dot m (U i)=determinant (V a) (V i) := by
        dsimp [m]; rw [perpendicular_dot]; dsimp [V,U,determinant]; ring
      exact id ▸ lt_of_le_of_ne hdet dne.symm
    obtain ⟨b,hb,bmax⟩ := H.exists_max_image (fun i => projectedSlope m (U i)) hH
    obtain ⟨ba,bb⟩ := Finset.mem_erase.mp hb
    have bz : b.val<z.val := (Bmem b).mp bb
    let v := perpendicular (U b)
    have relation (i : Fin (p.n+1)) : dot v (p.vertex i)-dot v (p.vertex a)=sideOf p a b i := by
      rw [← dot_sub,perpendicular_dot]; rfl
    have earlier (i : Fin (p.n+1)) (hi : i.val<k) : sideOf p a b i ≤ 0 := by
      by_cases eq : i=a
      · subst i; simp [sideOf,determinant]
      have mem : i∈H := Finset.mem_erase.mpr ⟨eq,(Bmem i).mpr hi⟩
      have h := (projectedSlope_le (mpos i mem) (mpos b hb)).mp (bmax i mem)
      change 0 ≤ determinant (U i) (U b) at h
      change determinant (U b) (U i) ≤ 0
      rw [show determinant (U b) (U i)= -determinant (U i) (U b) by dsimp [determinant]; ring]
      linarith
    have lateZ : 0<sideOf p a b z := by
      have h := mpos b hb
      rw [show sideOf p a b z=dot m (U b) by
        dsimp [sideOf,m]; rw [perpendicular_dot]; dsimp [V,U,determinant]; ring]
      exact h
    refine ⟨v,fun i j hi hj => ?_⟩
    have late : 0<sideOf p a b j := by
      by_cases same : z=j
      · rwa [← same]
      · exact (separated_chords p he a b z j ba.symm same az (lt_of_lt_of_le az hj)
          bz (lt_of_lt_of_le bz hj)).mp lateZ
    linarith only [late,earlier i hi,relation i,relation j]
  · obtain ⟨n',h'⟩ := vertex_exposed p he a
    refine ⟨n',fun i j hi hj => ?_⟩
    have eq : i=a := by
      by_contra no
      exact hH ⟨i,Finset.mem_erase.mpr ⟨no,(Bmem i).mpr hi⟩⟩
    subst i
    exact h' j (ne_of_gt (lt_of_lt_of_le az hj))
end CurvedProof
end

section


namespace CurvedProof.Curved
open Real
open CurvedProof.Algebra

def height (c s : ℝ) := s*(1-c)/V c
def tangentX (c : ℝ) := c*(3-4*c^2)
def tangentY (c s : ℝ) := s*(1-4*c^2)
def tangentRatio (c s : ℝ) :=
  (2*height c s*tangentX c - tangentY c s) /
  (tangentX c + 2*height c s*tangentY c s)
def arcAngle (c s : ℝ) := 2*arctan (tangentRatio c s)
def radius (c s : ℝ) := s/(2*c)
def straight (c s : ℝ) := V c/(4*c)-s*height c s

def candidateLength (α : ℝ) :=
  8*cos α*straight (cos α) (sin α) + 2*sin α*arcAngle (cos α) (sin α)

theorem factored_ratio {c s : ℝ} (hunit : s^2 = 1-c^2) (hv : V c ≠ 0) :
    tangentRatio c s = -s*F c/H c := by
  have hn : 2*height c s*tangentX c - tangentY c s = -s*F c / V c := by
    unfold height tangentX tangentY
    field_simp [hv]
    linarith only [tangent_numerator c s]
  have hd : tangentX c + 2*height c s*tangentY c s = H c / V c := by
    unfold height tangentX tangentY
    field_simp [hv]
    linarith only [tangent_denominator c s hunit]
  rw [tangentRatio,hn,hd,div_div_div_cancel_right₀ hv]

theorem factored_straight {c s : ℝ} (hunit : s^2 = 1-c^2) (hc : c ≠ 0) (hv : V c ≠ 0) :
    4*straight c s = J c/(c*V c) := by
  unfold straight height
  field_simp [hv,hc]
  linarith only [segment_numerator c s hunit]

theorem positive_parameters {α : ℝ} (ha : ValidAngle α) :
    0 < straight (cos α) (sin α) ∧ 0 ≤ tangentRatio (cos α) (sin α) ∧
    0 ≤ arcAngle (cos α) (sin α) ∧ arcAngle (cos α) (sin α) < 0.128 := by
  obtain ⟨_,_,hl,_⟩ := interval_cosine ha
  obtain ⟨hs,hv,hH,_,hJ,_,hf,hf'⟩ := coarse_parameters ha
  have hunit : (sin α)^2 = 1-(cos α)^2 := by linarith [sin_sq_add_cos_sq α]
  have hc : 0 < cos α := by linarith
  have hsp : 0 < sin α := by linarith
  have Hpos : 0 < H (cos α) := by linarith
  have hstr := factored_straight hunit hc.ne' hv.ne'
  have hpos := div_pos hJ (mul_pos hc hv)
  have hr := factored_ratio hunit hv.ne'
  have hr₀ : 0 ≤ tangentRatio (cos α) (sin α) := by
    rw [hr,neg_mul,← mul_neg]
    exact div_nonneg (mul_nonneg hsp.le (neg_nonneg.mpr hf')) Hpos.le
  have hr₁ : tangentRatio (cos α) (sin α) < 0.064 := by
    rw [hr, div_lt_iff₀ Hpos]
    have hprod := mul_le_mul_of_nonneg_right (sin_le_one α) (neg_nonneg.mpr hf')
    linarith
  refine ⟨by linarith,hr₀,?_,?_⟩
  · unfold arcAngle
    linarith [arctan_nonneg.mpr hr₀]
  · unfold arcAngle
    linarith [arctan_le_self hr₀]

theorem length_expanded {α : ℝ} (ha : ValidAngle α) :
    candidateLength α = 2*V (cos α) -
      8*(sin α)^2*cos α*(1-cos α)/V (cos α) + 4*sin α*arctan (tangentRatio (cos α) (sin α)) := by
  have hc : cos α ≠ 0 := by linarith [(interval_cosine ha).2.2.1]
  have hv := (coarse_parameters ha).2.1.ne'
  unfold candidateLength straight height arcAngle
  field_simp [hc,hv]
  ring

theorem at_eighty :
    tangentRatio (cos alpha80) (sin alpha80) = 0 ∧
    arcAngle (cos alpha80) (sin alpha80) = 0 ∧
    straight (cos alpha80) (sin alpha80) = 1/2 ∧
    height (cos alpha80) (sin alpha80) = sqrt 3/2 ∧
    candidateLength alpha80 = 4*cos alpha80 := by
  let c := cos alpha80
  let s := sin alpha80
  have hvalid : ValidAngle alpha80 := ⟨endpoint_angle_bounds.2.le, le_rfl⟩
  have hv := (coarse_parameters hvalid).2.1
  change 0 < V c at hv
  have hc : 0 < c := by dsimp [c]; linarith [angle80_bounds.1]
  have hs : 0 < s := by dsimp [s]; linarith [angle80_bounds.2.2]
  have unit : s^2 = 1-c^2 := by dsimp [c,s]; linarith [sin_sq_add_cos_sq alpha80]
  have root : F c = 0 := cos80_cubic
  have ht : tangentRatio c s = 0 := by rw [factored_ratio unit hv.ne',root]; simp
  have hd : arcAngle c s = 0 := by simp [arcAngle,ht]
  have he := factored_straight unit hc.ne' hv.ne'
  rw [J_cubic,root,add_zero] at he
  have hℓ : straight c s = 1/2 := by
    field_simp [hc.ne',hv.ne'] at he
    nlinarith only [he, mul_pos hc hv]
  have hh : height c s = sqrt 3 / 2 := by
    have hsq : (2*height c s)^2 = 3 := by
      unfold height
      field_simp [hv.ne']
      unfold V F at *
      grobner
    have hhpos : 0 ≤ 2*height c s := by
      have hc₁ : 0 < 1-c := by dsimp [c]; linarith [angle80_bounds.2.1]
      unfold height
      positivity
    have := Real.sqrt_sq hhpos
    rw [hsq] at this
    linarith
  refine ⟨ht,hd,hℓ,hh,?_⟩
  change 8*c*straight c s + 2*s*arcAngle c s = 4*c
  rw [hℓ,hd]
  ring

end CurvedProof.Curved
end

section


namespace CurvedProof.Curved
open Real
open CurvedProof.Algebra

def uT (c s : ℝ) : Point := (tangentX c, tangentY c s)
def uP (c s : ℝ) : Point := rotate (arcAngle c s) (uT c s)

def IP (c s : ℝ) : Point :=
  let I := uP c s - uT c s
  ((-c*I.1-s*I.2)/(2*c), (s*I.1-c*I.2)/(2*c))
def IR (c s : ℝ) : Point :=
  let I := uP c s - uT c s
  ((-c*I.1+s*I.2)/(2*c), (-s*I.1-c*I.2)/(2*c))

def A1 (c s : ℝ) := (tangentY c s - (IR c s).2)/V c
def A0 (c s : ℝ) := ((uP c s).1 + (IP c s).1)/s - 2*c*A1 c s
def w (c s : ℝ) := A0 c s + 2*c*A1 c s
def d0 (c s : ℝ) := c*A0 c s + A1 c s
def W (c s : ℝ) := A0 c s + 2*A1 c s + arcAngle c s/c
def middleX (c s : ℝ) := tangentX c + (IR c s).1 + 2*s*c*A1 c s

private theorem half_angle (t : ℝ) :
    cos (2*arctan t) = (1-t^2)/(1+t^2) ∧ sin (2*arctan t) = 2*t/(1+t^2) := by
  have hn : 0 < 1+t^2 := by positivity
  constructor
  · rw [cos_two_mul,cos_arctan,div_pow,sq_sqrt hn.le]
    field_simp; ring
  · rw [sin_two_mul,sin_arctan,cos_arctan]
    field_simp
    nlinarith only [sq_sqrt hn.le, congrArg (fun z : ℝ => t*z) (sq_sqrt hn.le)]

theorem angle_coordinates {c s : ℝ} (hu : s^2 = 1-c^2) (hv : V c ≠ 0) (hH : H c ≠ 0)
    (hD : D c ≠ 0) :
    cos (arcAngle c s) = ((H c)^2-s^2*(F c)^2)/D c ∧
    sin (arcAngle c s) = -2*s*F c*H c/D c := by
  have hd : (H c)^2+s^2*(F c)^2 = D c := by
    rw [hu]; unfold H F D; ring
  have hden : 1 + (-s*F c/H c)^2 = D c / (H c)^2 := by
    field_simp [hH]; linarith only [hd]
  obtain ⟨h₁,h₂⟩ := half_angle (tangentRatio c s)
  unfold arcAngle
  rw [h₁,h₂,factored_ratio hu hv,hden]
  constructor <;> field_simp [hH,hD]

def pX (c : ℝ) := 4-13*c-4*c^2+28*c^3-16*c^5
def pY (c : ℝ) := (4*c^2-2*c-1)*(4*c^2+2*c-3)

theorem tangent_start_coordinates {c s : ℝ} (hu : s^2 = 1-c^2)
    (hv : V c ≠ 0) (hH : H c ≠ 0) (hD : D c ≠ 0) :
    uP c s = (pX c / D c, s*pY c / D c) := by
  obtain ⟨hco,hsi⟩ := angle_coordinates hu hv hH hD
  ext <;> simp only [uP,rotate,uT,tangentX,tangentY,hco,hsi] <;>
    field_simp [hD] <;> simp only [H,F,pX,pY] <;> grobner

structure WeightIdentities (c s : ℝ) : Prop where
  ix : (IP c s).1 = s^2*(1-2*c)*F c/(c*D c)
  iy : (IP c s).2 = s*(2-c-2*c^2)*F c/(c*D c)
  rx : (IR c s).1 = s^2*(1+2*c-4*c^2)*(-F c)/(c*D c)
  first : s*A0 c s = (J c)^2/(c*V c*D c)
  side : s*A1 c s = 2*(1-c)^2*(1+c)*J c/(c*V c*D c)
  bottom : d0 c s = (2-c-2*c^2)*J c/(c*s*D c)
  atom : w c s = V c*J c/(c*s*D c)

theorem weight_identities {c s : ℝ} (hu : s^2 = 1-c^2) (hc : c ≠ 0) (hs : s ≠ 0)
    (hv : V c ≠ 0) (hH : H c ≠ 0) (hD : D c ≠ 0) : WeightIdentities c s := by
  have hstart := tangent_start_coordinates hu hv hH hD
  constructor <;>
    simp only [A0,A1,w,d0,IP,IR,hstart,uT,tangentX,tangentY,Prod.fst_sub,Prod.snd_sub] <;>
    field_simp [hc,hs,hD,hv] <;>
    simp only [pX,pY,J,V,D,F] <;> grobner

theorem disk_identities {c s : ℝ} (hu : s^2 = 1-c^2) (hc : c ≠ 0) (hs : s ≠ 0)
    (hv : V c ≠ 0) (hH : H c ≠ 0) (hD : D c ≠ 0) :
    1 - euclideanNorm (IP c s - (0,d0 c s))^2 = (w c s)^2*(8*c-8*c^3-1) ∧
    c*V c*D c*(middleX c s-1) = (c+1)*(1-2*c)*(1+2*c-4*c^2)*Algebra.Q c := by
  have e := weight_identities hu hc hs hv hH hD
  have side := (eq_div_iff (show c*V c*D c ≠ 0 by exact mul_ne_zero (mul_ne_zero hc hv) hD)).mp e.side
  constructor
  · rw [norm_sq]
    simp only [Prod.fst_sub,Prod.snd_sub,sub_zero,e.ix,e.iy,e.bottom,e.atom]
    field_simp [hc,hs,hD]
    simp only [J,V,D,F]
    grobner
  · unfold middleX tangentX
    rw [e.rx]
    field_simp [hc,hD]
    simp only [J,V,D,F,Algebra.Q] at side ⊢
    grobner

theorem middle_touches_iff {α : ℝ} (ha : ValidAngle α) :
    0 < middleX (cos α) (sin α) ∧ middleX (cos α) (sin α) ≤ 1 ∧
      (middleX (cos α) (sin α) = 1 ↔ α = alphaStar) := by
  let c := cos α
  let s := sin α
  obtain ⟨_,hstar,hl,hh⟩ := interval_cosine ha
  change c ≤ cStar at hstar
  change 0.173 < c at hl
  change c < 0.195 at hh
  obtain ⟨hs₀,hv,hH,hD,hJ,_,_,hf⟩ := coarse_parameters ha
  change 0 < V c at hv
  change 1.75 < H c at hH
  change 3.25 < D c at hD
  change 0 < J c at hJ
  change F c ≤ 0 at hf
  have hs : 0 < s := by dsimp [s]; linarith
  have hc : 0 < c := by linarith
  have hu : s^2 = 1-c^2 := by dsimp [c,s]; linarith [sin_sq_add_cos_sq α]
  have hH' : 0 < H c := by linarith
  have hD' : 0 < D c := by linarith
  have e := weight_identities hu hc.ne' hs.ne' hv.ne' hH'.ne' hD'.ne'
  have eq := (disk_identities hu hc.ne' hs.ne' hv.ne' hH'.ne' hD'.ne').2
  have hlin : 0 < 1-2*c := by linarith
  have hquad : 0 < 1+2*c-4*c^2 := by dyadic_interval +kernel [prec := 18]
  have fac : 0 < (c+1)*(1-2*c)*(1+2*c-4*c^2) := by positivity
  have den : 0 < c*V c*D c := by positivity
  have posA : 0 < A1 c s := by
    have h := e.side
    have hc₁ : 0 < 1-c := by linarith
    have hnum : 0 < 2*(1-c)^2*(1+c)*J c / (c*V c*D c) := by positivity
    exact pos_of_mul_pos_right (h ▸ hnum) hs.le
  have hnegF := neg_nonneg.mpr hf
  have hright : 0 ≤ (IR c s).1 := by rw [e.rx]; positivity
  have hb : 0 < tangentX c := by unfold tangentX; dyadic_interval +kernel [prec := 18]
  change 0 < middleX c s ∧ middleX c s ≤ 1 ∧ (middleX c s = 1 ↔ α=alphaStar)
  refine ⟨by unfold middleX; positivity, ?_⟩
  have hci : 1/6 ≤ c ∧ c ≤ 1/5 := by constructor <;> linarith
  have hsi : 1/6 ≤ cStar ∧ cStar ≤ 1/5 := by constructor <;> linarith [cStar_spec.1,cStar_spec.2.1]
  rcases lt_or_eq_of_le hstar with hlt | heq
  · have hq := Algebra.Q_strict_increase hci hsi hlt
    rw [cStar_spec.2.2] at hq
    have hm : middleX c s < 1 := by
      have h := mul_neg_of_pos_of_neg fac hq
      rw [← eq] at h
      exact sub_neg.mp (neg_of_mul_neg_right h den.le)
    have hα : α ≠ alphaStar := fun h => hlt.ne (show c=cStar by dsimp [c]; rw [h,endpoint_cos])
    exact ⟨hm.le,iff_of_false hm.ne hα⟩
  · have hq : Algebra.Q c = 0 := heq ▸ cStar_spec.2.2
    rw [hq,mul_zero] at eq
    have hm := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left den.ne')
    have hα : α = alphaStar := Real.strictAntiOn_cos.injOn
      ⟨(valid_angle_bounds ha).2.2.1.le,by linarith [(valid_angle_bounds ha).2.2.2,pi_pos]⟩
      ⟨arccos_nonneg _,arccos_le_pi _⟩ (endpoint_cos.symm ▸ heq)
    exact ⟨hm.le,iff_of_true hm hα⟩

end CurvedProof.Curved
end

section


namespace CurvedProof.Curved
open Real
open CurvedProof.Algebra

def Jturn (x : Point) : Point := (-x.2,x.1)
def P : Point := (-1/2,0)
def T (c s : ℝ) : Point := (0,height c s)
def Q : Point := (1/2,0)
def center (c s : ℝ) : Point := (-1/4+radius c s*height c s,-radius c s/2+height c s/2)

theorem center_rotation {α : ℝ} (hc : cos α ≠ 0) :
    center (cos α) (sin α) =
      (1/(2*cos α)) • (rotate α P + rotate (-α) (T (cos α) (sin α))) := by
  ext <;> simp [center,P,T,radius,rotate] <;> field_simp; ring

theorem tangent_unit {c s : ℝ} (h : s^2=1-c^2) : euclideanNorm (uT c s) = 1 := by
  unfold euclideanNorm
  rw [show (uT c s).1^2+(uT c s).2^2=1 by
    dsimp [uT,tangentX,tangentY]; grobner]
  exact sqrt_one

theorem norm_rotate (x : Point) (θ : ℝ) : euclideanNorm (rotate θ x) = euclideanNorm x := by
  unfold euclideanNorm
  congr 1
  dsimp [rotate]
  linear_combination (x.1^2+x.2^2)*(cos_sq_add_sin_sq θ)

theorem tangent_junctions {α : ℝ} (ha : ValidAngle α) :
    let c := cos α; let s := sin α
    euclideanNorm (uT c s) = 1 ∧ euclideanNorm (uP c s) = 1 ∧
    P + straight c s • uP c s = center c s + radius c s • Jturn (uP c s) ∧
    T c s - straight c s • uT c s = center c s + radius c s • Jturn (uT c s) := by
  dsimp only
  generalize hc_eq : cos α = c
  generalize hs_eq : sin α = s
  have unit : s^2=1-c^2 := by rw [← hs_eq,← hc_eq]; linarith [sin_sq_add_cos_sq α]
  obtain ⟨_,hv,hH,hD,_⟩ := coarse_parameters ha
  rw [hc_eq] at hv hH hD
  have hc : c ≠ 0 := by linarith [(interval_cosine ha).2.2.1]
  have hH' : H c ≠ 0 := by linarith
  have hD' : D c ≠ 0 := by linarith
  have start := tangent_start_coordinates unit hv.ne' hH' hD'
  refine ⟨tangent_unit unit, (norm_rotate _ _).trans (tangent_unit unit), ?_, ?_⟩
  · rw [start]
    ext <;> simp [P,center,radius,Jturn,height,straight] <;> field_simp [hc,hv.ne',hD'] <;>
      simp only [D,V,pX,pY] <;> grobner
  · ext <;> simp [T,center,radius,Jturn,uT,tangentX,tangentY,height,straight] <;>
      field_simp [hc,hv.ne'] <;> simp only [V] <;> grobner

theorem weight_and_length {α : ℝ} (ha : ValidAngle α) :
    let c := cos α; let s := sin α
    0 < A0 c s ∧ 0 < A1 c s ∧ 0 < W c s ∧
    s*W c s = 4*straight c s + s*arcAngle c s/c ∧
    s*W c s ≤ 2 ∧ candidateLength α = 2*s*c*W c s := by
  dsimp only
  let c := cos α
  let s := sin α
  obtain ⟨hslo,hv,hH,hD,hJ,_,_,hf⟩ := coarse_parameters ha
  change 0 < V c at hv
  change 1.75 < H c at hH
  change 3.25 < D c at hD
  change 0 < J c at hJ
  change F c ≤ 0 at hf
  have hc : 0 < c := by dsimp [c]; linarith [(interval_cosine ha).2.2.1]
  have hc' : 0 < 1-c := by dsimp [c]; linarith [(interval_cosine ha).2.2.2]
  have hs : 0 < s := by dsimp [s]; linarith
  have hh : 0 < H c := by linarith
  have hd : 0 < D c := by linarith
  have unit : s^2=1-c^2 := by dsimp [s,c]; linarith [sin_sq_add_cos_sq α]
  have e := weight_identities unit hc.ne' hs.ne' hv.ne' hh.ne' hd.ne'
  have a₀ : 0 < A0 c s := pos_of_mul_pos_right (e.first ▸ (by positivity)) hs.le
  have a₁ : 0 < A1 c s := pos_of_mul_pos_right (e.side ▸ (by positivity)) hs.le
  obtain ⟨_,ht,hδ,_⟩ := positive_parameters ha
  change 0 ≤ tangentRatio c s at ht
  change 0 ≤ arcAngle c s at hδ
  have mass : s*(A0 c s+2*A1 c s)=4*straight c s := by
    rw [mul_add,show s*(2*A1 c s)=2*(s*A1 c s) by ring,e.first,e.side,
      factored_straight unit hc.ne' hv.ne']
    field_simp [hc.ne',hv.ne',hd.ne']
    unfold J D
    ring
  have mass' : s*W c s=4*straight c s+s*arcAngle c s/c := by
    unfold W
    rw [mul_add,mass]; ring
  have lim : arcAngle c s ≤ 2*(-s*F c/H c) := by
    unfold arcAngle
    rw [← factored_ratio unit hv.ne']
    linarith [arctan_le_self ht]
  have upper : s*W c s ≤ 2 := by
    rw [mass',factored_straight unit hc.ne' hv.ne']
    have hcorr : F c*J c/(V c*H c) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hf hJ.le) (mul_pos hv hh).le
    have equiv : J c/(c*V c) + (s/c)*(2*(-s*F c/H c)) - 2 = F c*J c/(V c*H c) := by
      field_simp [hc.ne',hv.ne',hh.ne']
      have h1 := J_cubic c
      have h2 := H_factor c s unit
      grobner
    rw [show s*arcAngle c s/c = (s/c)*arcAngle c s by ring]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left lim (div_pos hs hc).le) _).trans
      (by linarith only [equiv,hcorr])
  change 0 < A0 c s ∧ 0 < A1 c s ∧ 0 < W c s ∧ _ ∧ _ ∧ _
  refine ⟨a₀,a₁,by unfold W; positivity,mass',upper,?_⟩
  change 8*c*straight c s+2*s*arcAngle c s = 2*s*c*W c s
  field_simp [hc.ne'] at mass'
  linarith only [mass']

def chord (a b : ℝ) := Jturn (direction a - direction b)

theorem chord_add (a z b : ℝ) : chord a z + chord z b = chord a b := by
  ext <;> simp [chord,Jturn,direction]

theorem chord_midpoint (a b : ℝ) :
    chord a b = (2*sin ((b-a)/2)) • direction ((a+b)/2) := by
  let m := (a+b)/2
  let t := (b-a)/2
  change chord a b = (2*sin t) • direction m
  have ha : a=m-t := by unfold m t; ring
  have hb : b=m+t := by unfold m t; ring
  unfold chord
  rw [ha,hb]
  ext <;> simp [Jturn,direction,cos_sub,sin_sub,cos_add,sin_add] <;> ring

end CurvedProof.Curved
end

section
namespace CurvedProof
open Real Set

theorem rotate_add_angle (θ φ : ℝ) (x : Point) : rotate θ (rotate φ x)=rotate (θ+φ) x := by
  ext <;> simp [rotate,cos_add,sin_add] <;> ring

def moved (p : Polygon) (ρ : ℝ) (t : Point) : Polygon := ⟨p.n,placement ρ t ∘ p.vertex⟩

def placementAffine (ρ : ℝ) (t : Point) : Point →ᵃ[ℝ] Point where
  toFun := placement ρ t
  linear := { toFun := rotate ρ
              map_add' := by intro x y; ext <;> simp [rotate] <;> ring
              map_smul' := by intro k x; ext <;> simp [rotate] <;> ring }
  map_vadd' := by intro x y; ext <;> simp [placement,rotate] <;> ring

theorem placement_injective (ρ : ℝ) (t : Point) : Function.Injective (placement ρ t) := by
  intro x y h
  have he : rotate ρ x=rotate ρ y := add_right_cancel h
  have := congrArg (rotate (-ρ)) he
  rw [rotate_add_angle,rotate_add_angle,neg_add_cancel] at this
  simpa [rotate] using this

theorem moved_length (p : Polygon) (ρ : ℝ) (t : Point) : (moved p ρ t).length=p.length := by
  have dist (x y : Point) : euclideanDist (placement ρ t x) (placement ρ t y)=euclideanDist x y := by
    unfold placement euclideanDist
    rw [add_sub_add_right_eq_sub,show rotate ρ x-rotate ρ y=rotate ρ (x-y) by ext <;> simp [rotate] <;> ring]
    exact Curved.norm_rotate _ _
  exact Finset.sum_congr rfl (fun i _ => dist _ _)

theorem moved_shortest {p : Polygon} (h : IsShortestVertexVisit p) (ρ : ℝ) (t : Point) :
    IsShortestVertexVisit (moved p ρ t) := by
  let f := placementAffine ρ t
  have fi : Function.Injective f := placement_injective ρ t
  refine ⟨fi.comp h.1,?_,?_⟩
  · intro i hi
    change Fin (p.n+1) at i
    apply h.2.1 i
    change f (p.vertex i) ∈ convexHull ℝ ((f ∘ p.vertex) '' {j | j ≠ i}) at hi
    rw [show (f ∘ p.vertex) '' {j | j≠i}=f '' (p.vertex '' {j | j≠i}) from (Set.image_image (⇑f) p.vertex {j : Fin (p.n+1) | j≠i}).symm,
      ← f.image_convexHull] at hi
    exact fi.mem_set_image.mp hi
  · intro σ
    change (moved p ρ t).length ≤ (moved (p.permute σ) ρ t).length
    rw [moved_length,moved_length]; exact h.2.2 σ

theorem moved_gauge (p : Polygon) (ρ : ℝ) (t : Point) (α θ : ℝ) :
    gauge α (moved p ρ t).vertices θ=gauge α p.vertices (θ+ρ) := by
  let q := moved p ρ t
  have np : p.vertices.Nonempty := ⟨_,⟨0,rfl⟩⟩
  have nq : q.vertices.Nonempty := ⟨_,⟨0,rfl⟩⟩
  have sample (u : Point) (i : Fin (p.n+1)) :
      dot (rotate (-θ) u) (q.vertex i)=dot (rotate (-(θ+ρ)) u) (p.vertex i)+dot (rotate (-θ) u) t := by
    change dot _ (rotate ρ _+t)=_
    rw [dot_add,dot_rotate,rotate_add_angle,show -ρ+ -θ= -(θ+ρ) by ring]
  have hs (u : Point) : support q.vertices (rotate (-θ) u)=
      support p.vertices (rotate (-(θ+ρ)) u)+dot (rotate (-θ) u) t := by
    obtain ⟨_,⟨i,rfl⟩,hi,_⟩ := support_attained np (finite_range _).isCompact (rotate (-(θ+ρ)) u)
    obtain ⟨_,⟨j,rfl⟩,hj,_⟩ := support_attained nq (finite_range _).isCompact (rotate (-θ) u)
    change Fin (p.n+1) at j
    have hp := (support_le_iff np (finite_range _).isCompact (rotate (-(θ+ρ)) u) _).mp le_rfl _ ⟨j,rfl⟩
    have hq := (support_le_iff nq (finite_range _).isCompact (rotate (-θ) u) _).mp le_rfl _ ⟨i,rfl⟩
    rw [hi] at hp
    rw [hj,sample u i,sample u j] at hq
    rw [hi,hj,sample u j]
    linarith only [hp,hq]
  change gauge α q.vertices θ=_
  simp only [gauge,hs]
  dsimp [dot,rotate,nPlus,nMinus,nZero]
  ring

def reversed (p : Polygon) : Polygon := p.permute Fin.revPerm

theorem reversed_vertices (p : Polygon) : (reversed p).vertices=p.vertices :=
  Fin.revPerm.surjective.range_comp p.vertex

theorem reversed_length (p : Polygon) : (reversed p).length=p.length := by
  change (∑ i : Fin p.n, euclideanDist (p.vertex i.succ.rev) (p.vertex i.castSucc.rev)) = _
  simp only [Fin.rev_succ,Fin.rev_castSucc]
  calc
    _ = ∑ i : Fin p.n, euclideanDist (p.vertex i.rev.succ) (p.vertex i.rev.castSucc) :=
      Finset.sum_congr rfl fun i _ => chord_symmetric _ _
    _ = _ := Equiv.sum_comp (Fin.revPerm (n:=p.n)) (fun i => euclideanDist (p.vertex i.succ) (p.vertex i.castSucc))

theorem reversed_shortest {p : Polygon} (h : IsShortestVertexVisit p) : IsShortestVertexVisit (reversed p) := by
  refine ⟨h.1.comp Fin.revPerm.injective,?_,?_⟩
  · intro i hi
    change Fin (p.n+1) at i
    apply h.2.1 i.rev
    apply convexHull_mono (s := (reversed p).vertex '' {j | j≠i}) _ hi
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j.rev,Fin.revPerm.injective.ne hj,rfl⟩
  · intro σ
    rw [reversed_length]
    exact h.2.2 (σ.trans Fin.revPerm)

end CurvedProof
end

section
namespace CurvedProof
open Real Set

def angularInterval (l r : ℝ) : Set ℝ :=
  {x | ∃ k : ℤ, l+(k:ℝ)*(2*π) ≤ x ∧ x ≤ r+(k:ℝ)*(2*π)}

theorem angular_mem {l r x : ℝ} (h : x ∈ Icc l r) : x ∈ angularInterval l r :=
  ⟨0,by simpa using h⟩

theorem reduce_to_turn (l x : ℝ) : ∃ k : ℤ, x-(k:ℝ)*(2*π) ∈ Ico l (l+2*π) := by
  let k := ⌊(x-l)/(2*π)⌋
  have h : 0<2*π := by positivity
  have hlo := (le_div_iff₀ h).mp (Int.floor_le ((x-l)/(2*π)))
  have hhi := (div_lt_iff₀ h).mp (Int.lt_floor_add_one ((x-l)/(2*π)))
  exact ⟨k,by dsimp [k]; constructor <;> linarith⟩

theorem angular_shift {l r x : ℝ} (n : ℤ) :
    x+(n:ℝ)*(2*π) ∈ angularInterval l r ↔ x ∈ angularInterval l r := by
  constructor
  · rintro ⟨k,h₁,h₂⟩
    exact ⟨k-n,by push_cast; constructor <;> linarith⟩
  · rintro ⟨k,h₁,h₂⟩
    exact ⟨k+n,by push_cast; constructor <;> linarith⟩

theorem angular_gap {l r x : ℝ} (lo : r-2*π<x) (hi : x<l) : x ∉ angularInterval l r := by
  rintro ⟨n,h₁,h₂⟩
  by_cases h : 0≤n
  · have hn : 0 ≤ (n:ℝ)*(2*π) := mul_nonneg (by exact_mod_cast h) (by positivity)
    linarith
  · have h' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith only [lo,h₂,mul_le_mul_of_nonneg_right h' (show 0≤2*π by positivity)]

theorem angular_gap_right {l r x : ℝ} (lo : r<x) (hi : x<l+2*π) : x ∉ angularInterval l r := by
  intro hx
  have he := (angular_shift (l := l) (r := r) (x := x-2*π) 1).mp (by simpa using hx)
  exact angular_gap (by linarith) (by linarith) he

def HasAntipodes (A : Set ℝ) : Prop := ∃ θ : ℝ, θ ∈ A ∧ θ+π ∈ A

theorem angular_antipodes_iff {l r : ℝ} (hr : l ≤ r) :
    HasAntipodes (angularInterval l r) ↔ π ≤ r-l := by
  constructor
  · rintro ⟨θ,⟨n,h₁,h₂⟩,⟨m,h₃,h₄⟩⟩
    by_cases h : m≤n
    · have hh := mul_le_mul_of_nonneg_right (show (m:ℝ)≤(n:ℝ) by exact_mod_cast h) (show 0≤2*π by positivity)
      linarith
    · have hh := mul_le_mul_of_nonneg_right (show (n:ℝ)+1≤(m:ℝ) by exact_mod_cast (show n+1 ≤ m by omega))
        (show 0≤2*π by positivity)
      linarith
  · intro h
    exact ⟨l,angular_mem ⟨le_rfl,hr⟩,angular_mem ⟨by linarith [pi_pos],by linarith⟩⟩

theorem angular_neg {l r x : ℝ} : -x ∈ angularInterval (-r) (-l) ↔ x ∈ angularInterval l r := by
  constructor <;> rintro ⟨n,h₁,h₂⟩ <;> exact ⟨-n,by push_cast; constructor <;> linarith⟩

theorem subarc_left {a b l r : ℝ} (proper : r-l<2*π) (h : angularInterval a b ⊆ angularInterval l r)
    (hm : l ∈ angularInterval a b) :
    ∃ n : ℤ, a+(n:ℝ)*(2*π)=l ∧ angularInterval a b=angularInterval l (l+(b-a)) := by
  obtain ⟨n,hn,hb⟩ := hm
  have he : a+(n:ℝ)*(2*π)=l := by
    apply le_antisymm hn
    by_contra! hl
    let v := max (a+(n:ℝ)*(2*π)) (r-2*π)
    have hv : v<l := max_lt hl (by linarith)
    let y := (v+l)/2
    have hy : y ∈ angularInterval a b :=
      ⟨n,by dsimp [y]; constructor <;> linarith [le_max_left (a+(n:ℝ)*(2*π)) (r-2*π)]⟩
    exact angular_gap (x := y) (by dsimp [y]; linarith [le_max_right (a+(n:ℝ)*(2*π)) (r-2*π)])
      (by dsimp [y]; linarith) (h hy)
  refine ⟨n,he,?_⟩
  ext x
  constructor
  · rintro ⟨k,h₁,h₂⟩; exact ⟨k-n,by push_cast; constructor <;> linarith⟩
  · rintro ⟨k,h₁,h₂⟩; exact ⟨k+n,by push_cast; constructor <;> linarith⟩

theorem subarc_right {a b l r : ℝ} (proper : r-l<2*π) (h : angularInterval a b ⊆ angularInterval l r)
    (hm : r ∈ angularInterval a b) :
    angularInterval a b=angularInterval (r-(b-a)) r := by
  have sub : angularInterval (-b) (-a) ⊆ angularInterval (-r) (-l) := by
    intro x hx
    have xh : -x ∈ angularInterval a b := angular_neg.mp (by simpa using hx)
    simpa using angular_neg.mpr (h xh)
  obtain ⟨_,_,hs⟩ := subarc_left (show -l- -r<2*π by linarith) sub (angular_neg.mpr hm)
  ext x
  rw [← angular_neg,hs,← angular_neg (l := r-(b-a)) (r := r)]
  rw [show -(r-(b-a))= -r+(-a- -b) by ring]

theorem first_half_turn {a b c d l r : ℝ} (proper : r-l<2*π) (wide : π ≤ r-l)
    (single : d-c<π)
    (cover : angularInterval a b ∪ angularInterval c d=angularInterval l r) :
    (angularInterval a b=angularInterval l (l+(b-a))) ∨
    (angularInterval a b=angularInterval (r-(b-a)) r) := by
  have H (x) : x ∈ angularInterval l r ↔ x ∈ angularInterval a b ∨ x ∈ angularInterval c d := by rw [← cover]; rfl
  have left := (H l).mp (angular_mem ⟨le_rfl,by linarith [pi_pos]⟩)
  have right := (H r).mp (angular_mem ⟨by linarith [pi_pos],le_rfl⟩)
  have ho : angularInterval a b ⊆ angularInterval l r := fun x hx => (H x).mpr (Or.inl hx)
  have hs : angularInterval c d ⊆ angularInterval l r := fun x hx => (H x).mpr (Or.inr hx)
  rcases left with hl|hl
  · obtain ⟨_,_,he⟩ := subarc_left proper ho hl
    exact Or.inl he
  rcases right with hr|hr
  · exact Or.inr (subarc_right proper ho hr)
  · obtain ⟨_,_,he⟩ := subarc_left proper hs hl
    rw [he] at hr
    exact False.elim (angular_gap_right (by linarith) (by linarith) hr)
end CurvedProof
end

section
namespace CurvedProof
open Real Set

def normalsOn (p : Polygon) (B : Finset (Fin (p.n+1))) : Set ℝ :=
  {θ | ∃ i ∈ B, SupportsAt p i θ}

private theorem threshold {ι : Type} [DecidableEq ι] (B C : Finset ι)
    (hb : B.Nonempty) (hc : C.Nonempty) (R : ι → ι → ℝ) :
    ∃ t : ℝ, ∀ u v : ℝ, 0≤v →
      ((∃ i ∈ B, ∀ j ∈ C, u≤v*R i j) ↔ u≤v*t) := by
  choose pick hmem hmin using fun i => C.exists_min_image (R i) hc
  obtain ⟨a,ha,hmax⟩ := B.exists_max_image (fun i => R i (pick i)) hb
  refine ⟨R a (pick a),fun u v hv => ⟨?_,?_⟩⟩
  · rintro ⟨i,hi,ht⟩
    exact (ht _ (hmem i)).trans (mul_le_mul_of_nonneg_left (hmax i hi) hv)
  · intro h
    exact ⟨a,ha,fun j hj => h.trans (mul_le_mul_of_nonneg_left (hmin a j hj) hv)⟩

theorem wins_iff (p : Polygon) (B : Finset (Fin (p.n+1))) (hb : B.Nonempty) (θ : ℝ) :
    θ ∈ normalsOn p B ↔ ∃ i ∈ B, ∀ j ∈ Bᶜ, dot (direction θ) (p.vertex j) ≤ dot (direction θ) (p.vertex i) := by
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,fun j _ => h j⟩
  · rintro ⟨i,hi,h⟩
    obtain ⟨a,ha,hmax⟩ := B.exists_max_image (fun j => dot (direction θ) (p.vertex j)) hb
    refine ⟨a,ha,fun j => ?_⟩
    by_cases hj : j∈B
    · exact hmax _ hj
    · exact (h j (Finset.mem_compl.mpr hj)).trans (hmax _ hi)

theorem polar_unit {n : Point} (hn : n≠0) : ∃ γ r : ℝ, 0<r ∧ n=r • direction γ := by
  let z : ℂ := ⟨n.1,n.2⟩
  have hz : z ≠ 0 := by
    intro e
    exact hn (Prod.ext (congrArg Complex.re e) (congrArg Complex.im e))
  exact ⟨z.arg,‖z‖,norm_pos_iff.mpr hz,
    Prod.ext (Complex.norm_mul_cos_arg z).symm (Complex.norm_mul_sin_arg z).symm⟩

private def slopeAngle (t : ℝ) := π/2-arctan t

private theorem slopeAngle_range (t : ℝ) : 0<slopeAngle t ∧ slopeAngle t<π := by
  dsimp [slopeAngle]
  constructor <;> linarith [arctan_lt_pi_div_two t,neg_pi_div_two_lt_arctan t]

private theorem slopeAngle_test (t : ℝ) {x : ℝ} (hx : x ∈ Icc 0 π) :
    cos x ≤ sin x*t ↔ slopeAngle t ≤ x := by
  have hβ := slopeAngle_range t
  have hR : 0<sqrt (1+t^2) := sqrt_pos.mpr (by positivity)
  have hsin : sin (x-slopeAngle t)=(sin x*t-cos x)/sqrt (1+t^2) := by
    rw [sin_sub,slopeAngle,cos_pi_div_two_sub,sin_pi_div_two_sub,sin_arctan,cos_arctan]
    ring
  have hs : 0 ≤ sin (x-slopeAngle t) ↔ slopeAngle t≤x := by
    constructor
    · intro h
      by_contra! hh
      exact (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hx.1])).not_ge h
    · intro h
      exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hx.2])
  rw [← hs,hsin,le_div_iff₀ hR,zero_mul,sub_nonneg]

theorem direction_add_basis (γ x : ℝ) (v : Point) :
    dot (direction (γ+x)) v=cos x*dot (direction γ) v+sin x*dot (perpendicular (direction γ)) v := by
  dsimp [dot,direction,perpendicular]; rw [cos_add,sin_add]; ring

theorem normal_period (p : Polygon) (B : Finset (Fin (p.n+1))) (x : ℝ) (k : ℤ) :
    x+(k:ℝ)*(2*π) ∈ normalsOn p B ↔ x ∈ normalsOn p B := by
  have he : direction (x+(k:ℝ)*(2*π))=direction x := by simp [direction,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]
  simp only [normalsOn,mem_ofPred_eq,SupportsAt,he]

theorem normals_arc_of_separated (p : Polygon) (B : Finset (Fin (p.n+1))) (hb : B.Nonempty)
    (hc : Bᶜ.Nonempty) (n : Point) (sep : ∀ i ∈ B, ∀ j ∈ Bᶜ, dot n (p.vertex i)<dot n (p.vertex j)) :
    ∃ l r : ℝ, l<r ∧ r-l<2*π ∧ normalsOn p B=angularInterval l r := by
  classical
  obtain ⟨i,hi⟩ := hb
  obtain ⟨j,hj⟩ := hc
  have hn : n≠0 := by intro e; have := sep i hi j hj; simp [e,dot] at this
  obtain ⟨γ,r,hr,hrep⟩ := polar_unit hn
  let X (i) := dot (direction γ) (p.vertex i)
  let Y (i) := dot (perpendicular (direction γ)) (p.vertex i)
  have xgap (i) (hi : i∈B) (j) (hj : j∈Bᶜ) : 0<X j-X i := by
    have h := sep i hi j hj
    simp only [hrep,show ∀ x : Point, dot (r • direction γ) x=r*dot (direction γ) x by intro x; simp [dot]; ring] at h
    exact sub_pos.mpr ((mul_lt_mul_iff_right₀ hr).mp h)
  let R (i j) := (Y i-Y j)/(X j-X i)
  obtain ⟨a,ha⟩ := threshold B Bᶜ ⟨i,hi⟩ ⟨j,hj⟩ R
  obtain ⟨b,hb'⟩ := threshold B Bᶜ ⟨i,hi⟩ ⟨j,hj⟩ (fun i j => -R i j)
  have read (x : ℝ) (i) (hi : i∈B) (j) (hj : j∈Bᶜ) :
      dot (direction (γ+x)) (p.vertex j) ≤ dot (direction (γ+x)) (p.vertex i) ↔ cos x ≤ sin x*R i j := by
    rw [direction_add_basis,direction_add_basis]
    dsimp only [R]
    rw [← mul_div_assoc,le_div_iff₀ (xgap i hi j hj)]
    change cos x*X j+sin x*Y j ≤ cos x*X i+sin x*Y i ↔ _
    constructor <;> intro h <;> linarith only [h]
  have up {x : ℝ} (hx : x∈Icc 0 π) : γ+x ∈ normalsOn p B ↔ slopeAngle a ≤ x := by
    rw [wins_iff p B ⟨i,hi⟩,← slopeAngle_test _ hx,← ha _ _ (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]
    constructor <;> rintro ⟨i,hi,hr⟩ <;> refine ⟨i,hi,fun j hj => ?_⟩
    · exact (read _ i hi j hj).mp (hr _ hj)
    · exact (read _ i hi j hj).mpr (hr _ hj)
  have down {x : ℝ} (hx : x∈Icc 0 π) : γ+(-x) ∈ normalsOn p B ↔ slopeAngle b ≤ x := by
    rw [wins_iff p B ⟨i,hi⟩,← slopeAngle_test _ hx,← hb' _ _ (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]
    have rd (i) (hi : i∈B) (j) (hj : j∈Bᶜ) := read (-x) i hi j hj
    simp only [cos_neg,sin_neg,neg_mul,← mul_neg] at rd
    constructor <;> rintro ⟨i,hi,hr⟩ <;> refine ⟨i,hi,fun j hj => ?_⟩
    · exact (rd i hi j hj).mp (hr _ hj)
    · exact (rd i hi j hj).mpr (hr _ hj)
  let l := γ+slopeAngle a
  let u := γ+2*π-slopeAngle b
  have ra := slopeAngle_range a
  have rb := slopeAngle_range b
  refine ⟨l,u,by dsimp [l,u]; linarith,by dsimp [l,u]; linarith,?_⟩
  have chart {y : ℝ} (hy : y∈Ico γ (γ+2*π)) : y∈normalsOn p B ↔ y∈Icc l u := by
    by_cases half : y≤γ+π
    · have ht := up (x:=y-γ) ⟨by linarith [hy.1],by linarith⟩
      rw [show γ+(y-γ)=y by ring] at ht
      rw [ht]
      change slopeAngle a≤y-γ ↔ γ+slopeAngle a≤y ∧ y≤γ+2*π-slopeAngle b
      constructor <;> intro h
      · constructor <;> linarith
      · linarith [h.1]
    · have ht := down (x:=γ+2*π-y) ⟨by linarith [hy.2],by linarith⟩
      rw [show γ+ -(γ+2*π-y)=y+(-1:ℤ)*(2*π) by push_cast; ring,normal_period] at ht
      rw [ht]
      change slopeAngle b≤γ+2*π-y ↔ γ+slopeAngle a≤y ∧ y≤γ+2*π-slopeAngle b
      constructor <;> intro h
      · constructor <;> linarith
      · linarith [h.2]
  ext θ
  constructor
  · intro ht
    obtain ⟨k,hk⟩ := reduce_to_turn γ θ
    have hm := (normal_period p B (θ-(k:ℝ)*(2*π)) k).mp (by simpa using ht)
    have h₁ := (chart hk).mp hm
    exact ⟨k,by constructor <;> linarith [h₁.1,h₁.2]⟩
  · rintro ⟨k,h₁,h₂⟩
    let t := θ-(k:ℝ)*(2*π)
    have h₃ : t∈Icc l u := ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
    have h₄ : t∈Ico γ (γ+2*π) := by dsimp [l,u] at h₃; constructor <;> linarith [h₃.1,h₃.2]
    simpa [t] using (normal_period p B t k).mpr ((chart h₄).mpr h₃)

end CurvedProof
end

section
namespace CurvedProof
open Real Set

def prefixIndices (p : Polygon) (k : ℕ) := Finset.univ.filter (fun i : Fin (p.n+1) => i.val<k)

@[simp] theorem mem_prefix {p : Polygon} {k : ℕ} {i : Fin (p.n+1)} : i∈prefixIndices p k ↔ i.val<k := by simp [prefixIndices]

theorem noncollinear_steps (p : Polygon) (h : ¬p.collinear) : 2≤p.n := by
  by_contra! h'
  apply h
  refine ⟨p.vertex 0,p.vertex (Fin.last p.n),fun i => ?_⟩
  have hi : i=0 ∨ i=Fin.last p.n := by
    by_cases e : i.val=0
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Fin.ext (by change i.val=p.n; omega))
  rcases hi with rfl|rfl
  · exact ⟨0,by norm_num,by norm_num,by simp⟩
  · exact ⟨1,by norm_num,by norm_num,by simp⟩

theorem prefix_normal_arc (p : Polygon) (he : IsShortestVertexVisit p) {k : ℕ} (hk : 0<k) (hk' : k≤p.n) :
    ∃ l r : ℝ, l<r ∧ r-l<2*π ∧ normalsOn p (prefixIndices p k)=angularInterval l r := by
  have h₁ : (prefixIndices p k).Nonempty := ⟨0,mem_prefix.mpr hk⟩
  have h₂ : (prefixIndices p k)ᶜ.Nonempty := ⟨Fin.last p.n,Finset.mem_compl.mpr (by simp [hk'.not_gt])⟩
  obtain ⟨n,hn⟩ := prefix_separating_direction p he k hk hk'
  exact normals_arc_of_separated p _ h₁ h₂ n (fun i hi j hj =>
    hn i j (mem_prefix.mp hi) (le_of_not_gt (fun h => Finset.mem_compl.mp hj (mem_prefix.mpr h))))

theorem direction_antipode (θ : ℝ) : direction (θ+π)= -direction θ := by ext <;> simp [direction]

private theorem singleton_no_pair (p : Polygon) (he : IsShortestVertexVisit p) (hn : 2≤p.n) (t : Fin (p.n+1)) :
    ¬HasAntipodes (normalsOn p {t}) := by
  rintro ⟨θ,⟨i,hi,h₁⟩,⟨j,hj,h₂⟩⟩
  simp only [Finset.mem_singleton] at hi hj
  subst i; subst j
  have equal (z : Fin (p.n+1)) : dot (direction θ) (p.vertex z)=dot (direction θ) (p.vertex t) := by
    have up := h₁ z
    have down := h₂ z
    rw [direction_antipode] at down
    apply le_antisymm up
    simpa only [show ∀ u x : Point, dot (-u) x = -dot u x by intro u x; simp [dot]; ring,neg_le_neg_iff] using down
  let j : Fin (p.n+1) := ⟨1,by omega⟩
  let k : Fin (p.n+1) := ⟨2,by omega⟩
  have nz := extreme_triple_determinant p he (i := 0) (j:=j) (k:=k)
    (by intro h; have := congrArg Fin.val h; norm_num [j] at this)
    (by intro h; have := congrArg Fin.val h; norm_num [k] at this)
    (by intro h; have := congrArg Fin.val h; norm_num [k,j] at this)
  let U := p.vertex j-p.vertex 0
  let V := p.vertex k-p.vertex 0
  have h₁ : dot (direction θ) U=0 := by dsimp [U]; rw [dot_sub,equal j,equal 0,sub_self]
  have h₂ : dot (direction θ) V=0 := by dsimp [V]; rw [dot_sub,equal k,equal 0,sub_self]
  have id : determinant U V = dot (direction θ) U*determinant (direction θ) V-
      dot (direction θ) V*determinant (direction θ) U := by
    dsimp [determinant,dot,direction]
    linear_combination - (U.1*V.2-U.2*V.1)*(cos_sq_add_sin_sq θ)
  exact nz (id.trans (by rw [h₁,h₂]; ring))

private theorem before_last_has_pair (p : Polygon) (he : IsShortestVertexVisit p) (hn : 2≤p.n) :
    HasAntipodes (normalsOn p (prefixIndices p p.n)) := by
  let z := Fin.last p.n
  let U := p.vertex z-p.vertex 0
  have ne : z ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp [z] at this; omega
  have Un : U ≠ 0 := sub_ne_zero.mpr (he.1.ne ne)
  have pn : perpendicular U ≠ 0 := by
    intro h; apply Un; apply Prod.ext
    · exact congrArg Prod.snd h
    · change U.2=0
      have hh := congrArg Prod.fst h
      change -U.2=0 at hh; linarith
  obtain ⟨θ,r,hr,eq⟩ := polar_unit pn
  have ep : dot (direction θ) (p.vertex z)=dot (direction θ) (p.vertex 0) := by
    have h : dot (perpendicular U) U=0 := by dsimp [perpendicular,dot]; ring
    rw [eq,show ∀ u x : Point, dot (r • u) x = r*dot u x by intro u x; simp [dot]; ring] at h
    exact sub_eq_zero.mp (dot_sub _ _ _ ▸ (mul_eq_zero.mp h).resolve_left hr.ne')
  have wit (φ : ℝ) (hφ : dot (direction φ) (p.vertex z)=dot (direction φ) (p.vertex 0)) :
      φ∈normalsOn p (prefixIndices p p.n) := by
    have ez : (0:Fin (p.n+1))∈prefixIndices p p.n := mem_prefix.mpr (by change 0<p.n; omega)
    apply (wins_iff p _ ⟨0,ez⟩ φ).mpr
    refine ⟨0,ez,fun i hi => ?_⟩
    have h : i=z := Fin.ext (by have h' := Finset.mem_compl.mp hi; rw [mem_prefix] at h'; change i.val=p.n; omega)
    rw [h]
    exact hφ.le
  refine ⟨θ,wit θ ep,wit _ ?_⟩
  rw [direction_antipode]
  simp [dot] at ep ⊢
  linarith only [ep]

structure FirstHalfTurn (p : Polygon) where
  top : Fin (p.n+1)
  oldWidth : ℝ
  left : ℝ
  right : ℝ
  width_pos : 0<oldWidth
  width_short : oldWidth<π
  half : π≤right-left
  proper : right-left<2*π
  after : normalsOn p (prefixIndices p (top.val+1))=angularInterval left right
  before : normalsOn p (prefixIndices p top.val)=angularInterval left (left+oldWidth) ∨
    normalsOn p (prefixIndices p top.val)=angularInterval (right-oldWidth) right

theorem first_semicircle (p : Polygon) (hn : ¬p.collinear) (he : IsShortestVertexVisit p) :
    Nonempty (FirstHalfTurn p) := by
  classical
  have hn' := noncollinear_steps p hn
  let prop (k : ℕ) := HasAntipodes (normalsOn p (prefixIndices p k))
  have ex : ∃ k, prop k := ⟨p.n,before_last_has_pair p he hn'⟩
  let k := Nat.find ex
  have has : prop k := Nat.find_spec ex
  have kmax : k≤p.n := Nat.find_min' ex (before_last_has_pair p he hn')
  have has1 : ¬prop 1 := by
    have one : prefixIndices p 1={0} := by ext i; simp only [mem_prefix,Finset.mem_singleton]; exact ⟨fun h => Fin.ext (by change i.val=0; omega),fun h => by subst i; exact Nat.zero_lt_one⟩
    dsimp [prop]; rw [one]; exact singleton_no_pair p he hn' _
  have kmin : 2≤k := by
    by_contra! low
    have cases : k=0 ∨ k=1 := by omega
    rcases cases with eq|eq
    · obtain ⟨_,⟨i,hi,_⟩,_⟩ := has
      have := mem_prefix.mp hi
      omega
    · exact has1 (eq ▸ has)
  let t : Fin (p.n+1) := ⟨k-1,by omega⟩
  have tk : t.val+1=k := by dsimp [t]; omega
  have kt : 0<t.val := by dsimp [t]; omega
  obtain ⟨a,b,hab,_,old⟩ := prefix_normal_arc p he kt (by omega)
  obtain ⟨l,r,hlr,proper,new⟩ := prefix_normal_arc p he (show 0<k by omega) kmax
  obtain ⟨n,hproj⟩ := vertex_exposed p he t
  have zero : (0:Fin (p.n+1)) ≠ t := by intro e; have := congrArg Fin.val e; simp at this; omega
  obtain ⟨c,d,hcd,_,single⟩ := normals_arc_of_separated p {t} (by simp)
    ⟨0,by simpa using zero⟩ n (by
      intro i hi j hj
      simp only [Finset.mem_singleton] at hi
      subst i
      exact hproj j (by simpa using hj))
  have w₁ : b-a<π := by
    apply lt_of_not_ge
    intro h
    apply (Nat.find_min ex (show t.val<k by omega))
    change HasAntipodes (normalsOn p (prefixIndices p t.val))
    rw [old]; exact (angular_antipodes_iff hab.le).mpr h
  have w₂ : d-c<π := by
    apply lt_of_not_ge
    intro h; apply singleton_no_pair p he hn' t
    rw [single]; exact (angular_antipodes_iff hcd.le).mpr h
  have wide : π≤r-l := by
    change HasAntipodes (normalsOn p (prefixIndices p k)) at has
    rw [new] at has; exact (angular_antipodes_iff hlr.le).mp has
  have cover : angularInterval a b ∪ angularInterval c d=angularInterval l r := by
    rw [← old,← single,← new]
    ext θ
    constructor
    · rintro (⟨i,hi,hs⟩|⟨i,hi,hs⟩)
      · exact ⟨i,mem_prefix.mpr (by have := mem_prefix.mp hi; omega),hs⟩
      · have := Finset.mem_singleton.mp hi
        exact ⟨i,mem_prefix.mpr (by subst i; omega),hs⟩
    · rintro ⟨i,hi,hs⟩
      have ih := mem_prefix.mp hi
      by_cases h : i.val<t.val
      · exact Or.inl ⟨i,mem_prefix.mpr h,hs⟩
      · have e : i=t := Fin.ext (by omega)
        exact Or.inr ⟨i,Finset.mem_singleton.mpr e,hs⟩
  refine ⟨⟨t,b-a,l,r,sub_pos.mpr hab,w₁,wide,proper,tk.symm ▸ new,?_⟩⟩
  rw [old]
  exact first_half_turn proper wide w₂ cover
end CurvedProof
end

section
namespace CurvedProof
open Real Set

theorem attained_index (p : Polygon) (θ : ℝ) : ∃ i, SupportsAt p i θ := by
  obtain ⟨i,_,h⟩ := Finset.univ.exists_max_image (fun i => dot (direction θ) (p.vertex i)) Finset.univ_nonempty
  exact ⟨i,fun j => h j (Finset.mem_univ _)⟩

private theorem support_closed (p : Polygon) (i : Fin (p.n+1)) {f : ℝ → ℝ} (hf : Continuous f) :
    IsClosed {x | SupportsAt p i (f x)} := by
  have eq : {x | SupportsAt p i (f x)} = ⋂ j, {x | dot (direction (f x)) (p.vertex j) ≤ dot (direction (f x)) (p.vertex i)} := by
    ext; simp [SupportsAt]
  rw [eq]
  exact isClosed_iInter fun j => isClosed_le (by unfold dot direction; fun_prop) (by unfold dot direction; fun_prop)

theorem one_sided_label (p : Polygon) (B : Finset (Fin (p.n+1))) {b e w : ℝ} (hw : 0<w)
    (h : ∀ x ∈ Ioo 0 w, b+e*x ∈ normalsOn p B) :
    ∃ i ∈ B, SupportsAt p i b ∧ ∃ x ∈ Ioo 0 w, SupportsAt p i (b+e*x) := by
  let f (x : ℝ) := b+e*x
  let A (i) := {x : ℝ | x∈Ioo 0 w ∧ SupportsAt p i (f x)}
  have cover : Ioo (0:ℝ) w ⊆ ⋃ i ∈ B, A i := by
    intro x hx
    obtain ⟨i,hi,hs⟩ := h x hx
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hx,hs⟩⟩
  have h₀ : (0:ℝ)∈closure (Ioo 0 w) := by rw [closure_Ioo hw.ne]; exact ⟨le_rfl,hw.le⟩
  have hh := closure_mono cover h₀
  rw [Finset.closure_biUnion] at hh
  obtain ⟨i,hi⟩ := mem_iUnion.mp hh
  obtain ⟨ib,ic⟩ := mem_iUnion.mp hi
  have contains : A i ⊆ {x | SupportsAt p i (f x)} := fun x hx => hx.2
  have zero := closure_minimal contains (support_closed p i (by dsimp [f]; fun_prop)) ic
  obtain ⟨x,hx⟩ := (show (closure (A i)).Nonempty from ⟨0,ic⟩).of_closure
  exact ⟨i,ib,by simpa [f] using (show SupportsAt p i (f 0) from zero),x,hx.1,hx.2⟩

structure OrientedSweep (p : Polygon) where
  top : Fin (p.n+1)
  base : ℝ
  sign : ℝ
  unit_sign : sign=1 ∨ sign= -1
  earlier : Fin (p.n+1)
  later : Fin (p.n+1)
  early_time : earlier<top
  late_time : top<later
  early_base : SupportsAt p earlier base
  late_base : SupportsAt p later base
  tangent_order : 0 ≤ sign*dot (perpendicular (direction base)) (p.vertex earlier-p.vertex later)
  highest : SupportsAt p top (base+sign*π)
  early_half : ∀ x ∈ Icc 0 π, ∃ i, i≤top ∧ SupportsAt p i (base+sign*x)
  late_half : ∀ x ∈ Icc 0 π, ∃ i, top ≤ i ∧ SupportsAt p i (base-sign*x)

private theorem assemble_sweep (p : Polygon) (t : Fin (p.n+1)) (b e w v : ℝ) (sg : e=1 ∨ e= -1)
    (hw : 0<w) (hw' : w<π) (hv : 0<v)
    (pre : ∀ x ∈ Ioo 0 w, b+e*x∈normalsOn p (prefixIndices p t.val))
    (post : ∀ x ∈ Ioo 0 v, b-e*x∉normalsOn p (prefixIndices p (t.val+1)))
    (half : ∀ x ∈ Icc 0 π, b+e*x∈normalsOn p (prefixIndices p (t.val+1)))
    (opp : ∀ x ∈ Ioc 0 π, b-e*x∉normalsOn p (prefixIndices p t.val))
    (tip : b+e*π∉normalsOn p (prefixIndices p t.val)) :
    Nonempty (OrientedSweep p) := by
  have after (φ : ℝ) (hx : φ∉normalsOn p (prefixIndices p (t.val+1))) :
      φ∈normalsOn p (prefixIndices p (t.val+1))ᶜ := by
    obtain ⟨j,hj⟩ := attained_index p φ
    exact ⟨j,Finset.mem_compl.mpr (fun h => hx ⟨j,h,hj⟩),hj⟩
  obtain ⟨i,ip,hi,δ,hδ,hiδ⟩ := one_sided_label p _ hw pre
  have pp (x) (hx : x∈Ioo 0 v) : b+ -e*x∈normalsOn p (prefixIndices p (t.val+1))ᶜ := by
    rw [show b+ -e*x=b-e*x by ring]; exact after _ (post x hx)
  obtain ⟨j,jp,hj,_⟩ := one_sided_label p _ hv pp
  have ilt : i<t := mem_prefix.mp ip
  have jlt : t<j := by
    have := Finset.mem_compl.mp jp
    rw [mem_prefix] at this
    change t.val<j.val; omega
  have tie := le_antisymm (hi j) (hj i)
  have tng : 0≤e*dot (perpendicular (direction b)) (p.vertex i-p.vertex j) := by
    have h := hiδ j
    simp only [direction_add_basis] at h
    rw [tie] at h
    have hd := sin_pos_of_pos_of_lt_pi hδ.1 (lt_trans hδ.2 hw')
    rw [dot_sub]
    rcases sg with he|he <;> rw [he] at h ⊢ <;> simp only [one_mul,neg_one_mul,sin_neg,cos_neg] at h ⊢
    · exact nonneg_of_mul_nonneg_right (by linarith only [h]) hd
    · exact nonneg_of_mul_nonneg_right (by linarith only [h]) hd
  have ht : SupportsAt p t (b+e*π) := by
    obtain ⟨k,hk,hks⟩ := half π ⟨pi_pos.le,le_rfl⟩
    have k₁ := mem_prefix.mp hk
    have k₂ : ¬k.val<t.val := fun h => tip ⟨k,mem_prefix.mpr h,hks⟩
    have eq : k=t := Fin.ext (by omega)
    rwa [← eq]
  refine ⟨⟨t,b,e,sg,i,j,ilt,jlt,hi,hj,tng,ht,?_,?_⟩⟩
  · intro x hx
    obtain ⟨k,hk,hs⟩ := half x hx
    exact ⟨k,Nat.le_of_lt_succ (mem_prefix.mp hk),hs⟩
  · intro x hx
    rcases eq_or_lt_of_le hx.1 with eq|pos
    · subst x; exact ⟨j,jlt.le,by simpa using hj⟩
    obtain ⟨k,hs⟩ := attained_index p (b-e*x)
    have hnot := opp x ⟨pos,hx.2⟩
    exact ⟨k,le_of_not_gt (fun h => hnot ⟨k,mem_prefix.mpr h,hs⟩),hs⟩

theorem oriented_sweep (p : Polygon) (hn : ¬p.collinear) (he : IsShortestVertexVisit p) :
    Nonempty (OrientedSweep p) := by
  obtain ⟨F⟩ := first_semicircle p hn he
  let l := F.left
  let r := F.right
  let w := F.oldWidth
  let v := 2*π-(r-l)
  have hw : 0<w := F.width_pos
  have hw' : w<π := F.width_short
  have wide : π≤r-l := F.half
  have hv : 0<v := by dsimp [v]; linarith [F.proper]
  rcases F.before with front|back
  · apply assemble_sweep p F.top l 1 w v (Or.inl rfl) hw hw' hv
    · intro x hx; rw [front,one_mul]; apply angular_mem; change l≤l+x ∧ l+x≤l+w; constructor <;> linarith [hx.1,hx.2]
    · intro x hx; rw [F.after,one_mul]; apply angular_gap <;> dsimp only [v,r,l] at * <;> linarith [hx.1,hx.2]
    · intro x hx; rw [F.after,one_mul]; apply angular_mem; change l≤l+x ∧ l+x≤r; constructor <;> linarith [hx.1,hx.2]
    · intro x hx; rw [front,one_mul]; apply angular_gap <;> dsimp only [l,w] at * <;> linarith [hx.1,hx.2]
    · rw [front,one_mul]; apply angular_gap_right <;> dsimp only [l,w] at * <;> linarith [pi_pos]
  · apply assemble_sweep p F.top r (-1) w v (Or.inr rfl) hw hw' hv
    · intro x hx; rw [back,neg_one_mul]; apply angular_mem; change r-w≤r+ -x ∧ r+ -x≤r; constructor <;> linarith [hx.1,hx.2]
    · intro x hx; rw [F.after,neg_one_mul,sub_neg_eq_add]; apply angular_gap_right <;> dsimp only [v,r,l] at * <;> linarith [hx.1,hx.2]
    · intro x hx; rw [F.after,neg_one_mul]; apply angular_mem; change l≤r+ -x ∧ r+ -x≤r; constructor <;> linarith [hx.1,hx.2]
    · intro x hx; rw [back,neg_one_mul,sub_neg_eq_add]; apply angular_gap_right <;> dsimp only [r,w] at * <;> linarith [hx.1,hx.2]
    · rw [back,neg_one_mul]; apply angular_gap <;> dsimp only [r,w] at * <;> linarith [pi_pos]
end CurvedProof
end

section


namespace CurvedProof
open Real Finset

def contactLabel : Fin 7 → Contact := ![.p,.a,.bl,.top,.br,.d,.q]

theorem sum_seven {E : Type*} [AddCommMonoid E] (f : Fin 7 → E) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_succ,add_assoc]

def earlyNumerator (c : ℝ) : Fin 7 → Point :=
  let v := 1-2*c^2
  ![(0,-(19+2*c)), (-2*(1+30*c),2*c*(1+30*c)), (-16*c,8*v),
    (0,19+2*c), (60*c,30*v-(19+2*c)), (2*(1+8*c),2*c*(1+8*c)), (0,-(19+2*c))]

def earlyForce (c s : ℝ) (j : Fin 7) : Point :=
  ((earlyNumerator c j).1/20, (earlyNumerator c j).2/(20*s))

private theorem scaled_radius {x y c s : ℝ} (hs : 0 < s) (hu : s^2 = 1-c^2)
    (h : 0 ≤ (9801-25*x^2)*(1-c^2)-25*y^2) :
    euclideanNorm (x/20,y/(20*s)) ≤ 99/100 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [norm_sq]
  change (x/20)^2+(y/(20*s))^2 ≤ (99/100:ℝ)^2
  rw [← hu] at h
  field_simp
  nlinarith only [h]

set_option maxHeartbeats 2500000 in
private theorem early_cut {c s : ℝ} (hl : 0.173 ≤ c) (hr : c ≤ 0.195) (hs : 0 < s)
    (hu : s^2 = 1-c^2) (active : Fin 7 → Bool)
    (hbefore : active 3 = true → active 0 = true ∧ active 1 = true ∧ active 2 = true)
    (hafter : active 4 = true ∨ active 5 = true ∨ active 6 = true → active 3 = true)
    (hearly : active 0 = true → active 1 = true → active 2 = true) :
    euclideanNorm (∑ j, if active j then earlyForce c s j else 0) ≤ 99/100 := by
  let nums := ∑ j, if active j then earlyNumerator c j else (0:Point)
  have normForm : (∑ j, if active j then earlyForce c s j else (0:Point)) =
      (nums.1/20,nums.2/(20*s)) := by
    ext <;> simp only [nums,Prod.fst_sum,Prod.snd_sum,Finset.sum_div]
    all_goals apply sum_congr rfl; intro i _; by_cases h : active i <;> simp [h,earlyForce]
  rw [normForm]
  apply scaled_radius hs hu
  simp only [nums,sum_seven]
  by_cases h0 : active 0 = true <;> by_cases h1 : active 1 = true <;>
    by_cases h2 : active 2 = true <;> by_cases h3 : active 3 = true <;>
    by_cases h4 : active 4 = true <;> by_cases h5 : active 5 = true <;>
    by_cases h6 : active 6 = true
  all_goals try solve | exfalso; tauto
  all_goals simp [earlyNumerator,h0,h1,h2,h3,h4,h5,h6]
  all_goals ring_nf
  all_goals dyadic_interval +kernel [prec := 18, binSplit := 3]

theorem early_left_bound {α : ℝ} {p : Polygon} (h : SevenContacts α p)
    (hc₀ : 0.173 ≤ cos α) (hc₁ : cos α ≤ 0.195) (hs : 0 < sin α)
    (he : h.index .bl < h.index .p ∨ h.index .bl < h.index .a) :
    (1/20)*gauge α p.vertices 0 + (3/4)*gauge α p.vertices (π-α) +
      (1/5)*gauge α p.vertices (π+α) ≤ (99/100)*(sin α/2)*p.length := by
  let c := cos α
  let s := sin α
  let ix (j : Fin 7) := h.index (contactLabel j)
  have hu : s^2=1-c^2 := by dsimp [c,s]; linarith [sin_sq_add_cos_sq α]
  have hz : ∑ j, earlyForce c s j = 0 := by
    rw [sum_seven]
    ext <;> simp [earlyForce,earlyNumerator] <;> ring
  have hcut (k : ℕ) (_ : k < p.n) :
      euclideanNorm (∑ j, if (ix j).val ≤ k then earlyForce c s j else 0) ≤ 99/100 := by
    let mask (j : Fin 7) := decide ((ix j).val ≤ k)
    have ord₁ := h.left_before
    have ord₂ := h.right_after
    suffices H : euclideanNorm (∑ j, if mask j then earlyForce c s j else 0) ≤ 99/100 by
      simpa only [mask,decide_eq_true_eq] using H
    apply early_cut hc₀ hc₁ hs hu mask
    all_goals simp only [mask,decide_eq_true_eq]
    all_goals simp [ix,contactLabel]
    all_goals omega
  have length := labeled_projection_bound p ix (earlyForce c s) (99/100) hz hcut
  rw [sum_seven] at length
  have P := h.left_base
  have Q := h.right_base
  have top := h.support_top (h.index .br)
  simp [direction,dot] at top
  have e := three_readings h
  rw [e.base,e.right,e.left]
  change 0 < s at hs
  dsimp [SevenContacts.atPoint,dot]
  simp [ix,contactLabel,earlyForce,earlyNumerator,P,Q,dot] at length
  field_simp [hs.ne'] at length
  have hk : 0 ≤ (19+2*c)*((p.vertex (h.index .top)).2-(p.vertex (h.index .br)).2) := by
    apply mul_nonneg _ (sub_nonneg.mpr top)
    change 0 ≤ 19+2*cos α
    linarith
  dsimp [c,s] at *
  nlinarith only [length,hk]

end CurvedProof
end

section


namespace CurvedProof
open Real Finset

private def pairForce (a b q : ℝ) : Fin 7 → Point :=
  ![(0,-(a+q)),(-1/2,q),(-b,a),(0,0),(b,a),(1/2,q),(0,-(a+q))]

private theorem pair_cut {a b q : ℝ} (hsq : a^2=3/4)
    (h₁ : 0 ≤ a) (h₂ : a < 0.875) (h₃ : 0 ≤ b) (h₄ : b < 0.375)
    (h₅ : 0 ≤ q) (h₆ : q < 0.125) (mask : Fin 7 → Bool)
    (hl : mask 2 = true → mask 0 = true ∧ mask 1 = true)
    (hm : mask 4 = true → mask 2 = true)
    (hr : mask 5 = true ∨ mask 6 = true → mask 4 = true) :
    euclideanNorm (∑ j, if mask j then pairForce a b q j else 0) ≤ 1 := by
  have hsum : (a+q)^2 ≤ 1 := by nlinarith [mul_self_le_mul_self (show 0 ≤ a+q by linarith) (show a+q ≤ 1 by linarith)]
  have hq : q^2 ≤ (1/8:ℝ)^2 := by nlinarith [mul_self_le_mul_self h₅ (show q ≤ 1/8 by linarith)]
  have hb : (b+1/2)^2 ≤ 1 := by nlinarith [mul_self_le_mul_self (show 0 ≤ b+1/2 by linarith) (show b+1/2 ≤ 1 by linarith)]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [norm_sq,sum_seven]
  by_cases p0 : mask 0 = true <;> by_cases p1 : mask 1 = true <;>
    by_cases p2 : mask 2 = true <;> by_cases p4 : mask 4 = true <;>
    by_cases p5 : mask 5 = true <;> by_cases p6 : mask 6 = true
  all_goals try solve | exfalso; tauto
  all_goals by_cases p3 : mask 3 = true <;> simp [pairForce,p0,p1,p2,p3,p4,p5,p6]
  all_goals ring_nf
  all_goals first | (apply abs_le.mpr; constructor <;> linarith) | nlinarith only [hsq,hsum,hq,hb]

theorem grouped_eighty_bound {p : Polygon} (h : SevenContacts alpha80 p) (group : h.grouped) :
    min (min (gauge alpha80 p.vertices 0) (gauge alpha80 p.vertices (π-alpha80)))
      (gauge alpha80 p.vertices (π+alpha80)) ≤ sin alpha80/2*p.length := by
  let c := cos alpha80
  let s := sin alpha80
  let a := sqrt 3/2
  let b := 3*c/(2*(1-c))
  let q := c/(2*s)
  let t := 3/(8*(1-c))
  have hc₀ : 0.173 < c := angle80_bounds.1
  have hc₁ : c < 0.175 := angle80_bounds.2.1
  have hs₀ : 0.98 < s := angle80_bounds.2.2
  have hs : 0 < s := by linarith
  have hc : 0 < c := by linarith
  have hc' : 0 < 1-c := by linarith
  have hunit : s^2+c^2=1 := sin_sq_add_cos_sq alpha80
  have hcub : 8*c^3-6*c+1=0 := cos80_cubic
  have htri := sin_three_mul alpha80
  rw [show 3*alpha80 = π/3+π by unfold alpha80; ring,sin_add_pi,sin_pi_div_three] at htri
  change -a = 3*s - 4*s^3 at htri
  have hsq : a^2=3/4 := by dsimp [a]; rw [div_pow,sq_sqrt (by norm_num)]; norm_num
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a < 0.875 := by nlinarith [sq_nonneg (a-0.875)]
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hb' : b < 0.375 := by apply (div_lt_iff₀ (show 0<2*(1-c) by positivity)).mpr; linarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q < 0.125 := by apply (div_lt_iff₀ (show 0<2*s by positivity)).mpr; linarith
  let ix (j : Fin 7) := h.index (contactLabel j)
  have hz : ∑ j, pairForce a b q j = 0 := by
    rw [sum_seven]; ext <;> simp [pairForce]; ring
  have hcut (k : ℕ) (_ : k < p.n) :
      euclideanNorm (∑ j, if (ix j).val ≤ k then pairForce a b q j else 0) ≤ 1 := by
    let mask (j : Fin 7) := decide ((ix j).val ≤ k)
    have hl := max_le_iff.mp group.1
    have hr := le_min_iff.mp group.2
    have hl' := h.left_before.2.2
    have hr' := h.right_after.1
    suffices H : euclideanNorm (∑ j, if mask j then pairForce a b q j else 0) ≤ 1 by
      simpa only [mask,decide_eq_true_eq] using H
    apply pair_cut hsq ha ha' hb hb' hq hq' mask
    all_goals simp only [mask,decide_eq_true_eq]
    all_goals simp [ix,contactLabel]
    all_goals omega
  have hlen := labeled_projection_bound p ix (pairForce a b q) 1 hz hcut
  rw [sum_seven,one_mul] at hlen
  simp [ix,contactLabel,pairForce,dot,h.left_base,h.right_base] at hlen
  let g₀ := gauge alpha80 p.vertices 0
  let g₁ := gauge alpha80 p.vertices (π-alpha80)
  let g₂ := gauge alpha80 p.vertices (π+alpha80)
  let m := min (min g₀ g₁) g₂
  have h₀ : m ≤ g₀ := (min_le_left ..).trans (min_le_left ..)
  have h₁ : m ≤ g₁ := (min_le_left ..).trans (min_le_right ..)
  have h₂ : m ≤ g₂ := min_le_right ..
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : 0 < 1-2*t := by
    dsimp [t]
    field_simp
    linarith
  have hmid : 2*t*(1-2*c^2) = s*a := by
    dsimp [t]
    field_simp
    grobner
  have hbase : (1-2*t+2*c*t) = 1/4 := by dsimp [t]; field_simp; ring
  have hbcoef : 4*c*t=b := by dsimp [t,b]; field_simp; norm_num
  have hqcoef : 2*s*q=c := by dsimp [q]; field_simp
  have hw : 2*((1-2*t)*g₀+t*g₁+t*g₂) ≤ s*p.length := by
    dsimp [g₀,g₁,g₂]
    have read := three_readings h
    rw [read.base,read.right,read.left]
    simp only [dot,SevenContacts.atPoint]
    change _ ≤ s*p.length
    generalize (p.vertex (h.index .a)).1 = ax at *
    generalize (p.vertex (h.index .a)).2 = ay at *
    generalize (p.vertex (h.index .bl)).1 = lx at *
    generalize (p.vertex (h.index .bl)).2 = ly at *
    generalize (p.vertex (h.index .br)).1 = rx at *
    generalize (p.vertex (h.index .br)).2 = ry at *
    generalize (p.vertex (h.index .d)).1 = dx at *
    generalize (p.vertex (h.index .d)).2 = dy at *
    have heq :
        2*((1-2*t)*(-s*ax+c*ay+(s*dx+c*dy))+
          t*(2*s*c*rx+(1-2*c^2)*ry+2*c*(-s*ax+c*ay))+
          t*(-(2*s*c)*lx+(1-2*c^2)*ly+2*c*(s*dx+c*dy))) =
        s*(-ax/2+q*ay-b*lx+a*ly+b*rx+a*ry+dx/2+q*dy) := by
      linear_combination 2*(-s*ax+s*dx+c*ay+c*dy)*hbase +
        (ly+ry)*hmid + s*(rx-lx)*hbcoef - (ay+dy)/2*hqcoef
    apply heq.trans_le
    apply mul_le_mul_of_nonneg_left _ hs.le
    linarith only [hlen]
  change m ≤ s/2*p.length
  linarith only [hw,mul_le_mul_of_nonneg_left h₀ ht'.le,mul_le_mul_of_nonneg_left h₁ ht.le,
    mul_le_mul_of_nonneg_left h₂ ht.le]

end CurvedProof
end

section
namespace CurvedProof
open Real

def flipPoint (d : ℝ) (x : Point) : Point := (d-x.1,x.2)
def flipReverse (d : ℝ) (p : Polygon) : Polygon :=
  ⟨p.n,fun i => flipPoint d (p.vertex i.rev)⟩

theorem flip_distance (d : ℝ) (x y : Point) :
    euclideanDist (flipPoint d x) (flipPoint d y) = euclideanDist y x := by
  unfold euclideanDist euclideanNorm
  congr 1
  dsimp [flipPoint]
  ring

theorem flipReverse_length (d : ℝ) (p : Polygon) : (flipReverse d p).length = p.length := by
  change (∑ i : Fin p.n, euclideanDist (flipPoint d (p.vertex i.succ.rev))
    (flipPoint d (p.vertex i.castSucc.rev))) = _
  simp only [flip_distance,Fin.rev_succ,Fin.rev_castSucc]
  exact Equiv.sum_comp (Fin.revPerm (n := p.n))
    (fun i => euclideanDist (p.vertex i.succ) (p.vertex i.castSucc))

theorem flip_support {p : Polygon} (d : ℝ) {i : Fin (p.n+1)} {φ ψ : ℝ}
    (he : ψ=π-φ) (h : SupportsAt p i ψ) : SupportsAt (flipReverse d p) i.rev φ := by
  intro j
  have h' := h j.rev
  rw [he] at h'
  simp [dot,direction,cos_pi_sub,sin_pi_sub] at h'
  change dot (direction φ) (flipPoint d (p.vertex j.rev)) ≤
    dot (direction φ) (flipPoint d (p.vertex i.rev.rev))
  simp [Fin.rev_rev,dot,flipPoint,direction]
  linarith only [h']

def mirrorLabel : Contact → Contact
  | .p => .q | .a => .d | .bl => .br | .top => .top | .br => .bl | .d => .a | .q => .p

def reversedContacts {α : ℝ} {p : Polygon} (h : SevenContacts α p) :
    SevenContacts α (flipReverse h.baseWidth p) where
  index i := (h.index (mirrorLabel i)).rev
  baseWidth := h.baseWidth
  width_pos := h.width_pos
  left_base := by simp [flipReverse,flipPoint,mirrorLabel,h.right_base]
  right_base := by simp [flipReverse,flipPoint,mirrorLabel,h.left_base]
  above_base := fun i => h.above_base i.rev
  support_a := flip_support _ (by ring) h.support_d
  support_bl := flip_support _ (by ring) h.support_br
  support_top := flip_support _ (by ring) h.support_top
  support_br := flip_support _ (by ring) h.support_bl
  support_d := flip_support _ (by ring) h.support_a
  left_before := ⟨Fin.rev_le_rev.mpr h.right_after.2.2, Fin.rev_le_rev.mpr h.right_after.2.1,
    Fin.rev_le_rev.mpr h.right_after.1⟩
  right_after := ⟨Fin.rev_le_rev.mpr h.left_before.2.2, Fin.rev_le_rev.mpr h.left_before.2.1,
    Fin.rev_le_rev.mpr h.left_before.1⟩

theorem early_right_bound {α : ℝ} {p : Polygon} (h : SevenContacts α p)
    (hc₀ : 0.173 ≤ cos α) (hc₁ : cos α ≤ 0.195) (hs : 0 < sin α)
    (he : h.index .d < h.index .br ∨ h.index .q < h.index .br) :
    (1/20)*gauge α p.vertices 0 + (1/5)*gauge α p.vertices (π-α) +
      (3/4)*gauge α p.vertices (π+α) ≤ (99/100)*(sin α/2)*p.length := by
  let h' := reversedContacts h
  have he' : h'.index .bl < h'.index .p ∨ h'.index .bl < h'.index .a := by
    rcases he with hd|hq
    · exact Or.inr (Fin.rev_lt_rev.mpr hd)
    · exact Or.inl (Fin.rev_lt_rev.mpr hq)
  have Hb := early_left_bound h' hc₀ hc₁ hs he'
  have a := three_readings h
  have b := three_readings h'
  rw [b.base,b.left,b.right,flipReverse_length] at Hb
  rw [a.base,a.left,a.right]
  simp [h',SevenContacts.atPoint,reversedContacts,mirrorLabel,flipReverse,flipPoint,dot] at Hb
  dsimp [SevenContacts.atPoint,dot]
  linarith only [Hb]

theorem ungrouped_bound {α : ℝ} {p : Polygon} (h : SevenContacts α p)
    (hc₀ : 0.173 ≤ cos α) (hc₁ : cos α ≤ 0.195) (hs : 0 < sin α)
    (hg : ¬ h.grouped) :
    min (min (gauge α p.vertices 0) (gauge α p.vertices (π-α)))
      (gauge α p.vertices (π+α)) ≤ (99/100)*(sin α/2)*p.length := by
  let m := min (min (gauge α p.vertices 0) (gauge α p.vertices (π-α))) (gauge α p.vertices (π+α))
  have hb : m ≤ gauge α p.vertices 0 := (min_le_left ..).trans (min_le_left ..)
  have hl : m ≤ gauge α p.vertices (π+α) := min_le_right ..
  have hr : m ≤ gauge α p.vertices (π-α) := (min_le_left ..).trans (min_le_right ..)
  change m ≤ _
  by_cases he : h.index .bl < h.index .p ∨ h.index .bl < h.index .a
  · linarith only [hb,hr,hl,early_left_bound h hc₀ hc₁ hs he]
  · have he' : h.index .d < h.index .br ∨ h.index .q < h.index .br := by
      simp only [SevenContacts.grouped, max_le_iff, le_min_iff] at hg
      omega
    linarith only [hb,hr,hl,early_right_bound h hc₀ hc₁ hs he']

end CurvedProof
end

section


namespace CurvedProof
open Real Set

def NormalSweepAt (α : ℝ) : Prop :=
  ∀ p : Polygon, ¬ p.collinear → ∃ q : Polygon, ∃ phase : ℝ,
    q.length ≤ p.length ∧ (∀ θ, gauge α p.vertices (θ+phase) = gauge α q.vertices θ) ∧
    Nonempty (SweepFrame α q)

private theorem choose_three (x y z b : ℝ) (h : min (min x y) z ≤ b) :
    x ≤ b ∨ y ≤ b ∨ z ≤ b := by simpa only [min_le_iff,or_assoc] using h

theorem eighty_seven_contacts {p : Polygon} (h : SevenContacts alpha80 p) :
    ∃ θ, gauge alpha80 p.vertices θ ≤ (sin alpha80/2)*p.length := by
  have hs : 0 < sin alpha80 := by linarith [angle80_bounds.2.2]
  suffices H : min (min (gauge alpha80 p.vertices 0) (gauge alpha80 p.vertices (π-alpha80)))
      (gauge alpha80 p.vertices (π+alpha80)) ≤ (sin alpha80/2)*p.length by
    rcases choose_three _ _ _ _ H with h₁|h₂|h₃
    exacts [⟨_,h₁⟩,⟨_,h₂⟩,⟨_,h₃⟩]
  by_cases hg : h.grouped
  · exact grouped_eighty_bound h hg
  · have h₁ := ungrouped_bound h angle80_bounds.1.le (by linarith [angle80_bounds.2.1]) hs hg
    exact h₁.trans (by nlinarith only [mul_nonneg hs.le p.length_nonneg])

theorem eighty_of_sweep (sweep : NormalSweepAt alpha80) :
    (∀ γ : Path, ∃ θ, gauge alpha80 γ.trace θ ≤ sin alpha80/2*γ.length) ∧
    IsLeast (escapeSpectrum alpha80) (4*cos alpha80) ∧ escapeLength alpha80 = 4*cos alpha80 := by
  have hc : 0 < cos alpha80 := by linarith [angle80_bounds.1]
  have hs : 0 < sin alpha80 := by linarith [angle80_bounds.2.2]
  have hk : 0 ≤ sin alpha80/2 := by positivity
  have allPolys (p : Polygon) : ∃ θ, gauge alpha80 p.vertices θ ≤ sin alpha80/2*p.length := by
    by_cases h : p.collinear
    · obtain ⟨θ,hθ⟩ := segment_bound alpha80_range p h
      refine ⟨θ,hθ.trans (mul_le_mul_of_nonneg_right ?_ p.length_nonneg)⟩
      nlinarith only [mul_le_mul_of_nonneg_left angle80_bounds.2.1.le hs.le,hs]
    · obtain ⟨q,φ,hlen,hg,⟨hf⟩⟩ := sweep p h
      obtain ⟨θ,hθ⟩ := eighty_seven_contacts hf.toSevenContacts
      exact ⟨θ+φ,hg θ ▸ hθ.trans (mul_le_mul_of_nonneg_left hlen hk)⟩
  have allPaths := polygonal_transfer hc.le hk allPolys
  have shorter (γ : Path) (hL : γ.length < 4*cos alpha80) :
      ∃ θ t, FitsInterior alpha80 θ t γ.trace := by
    obtain ⟨θ,he⟩ := allPaths γ
    refine ⟨θ,(interior_fit_iff alpha80_range γ.trace_nonempty γ.trace_compact θ).mpr ?_⟩
    linarith only [he,mul_lt_mul_of_pos_left hL (div_pos hs (by norm_num : (0:ℝ)<2))]
  have least := least_escape_from_upper_and_lower _ _ _ critical_V.2 critical_V.1 shorter
  exact ⟨allPaths,least,escapeLength_eq_of_isLeast least⟩

namespace Curved

def OrdinaryOrderAt (α : ℝ) : Prop :=
  ∀ (p : Polygon) (h : SweepFrame α p), h.toSevenContacts.grouped →
    ∃ θ, W (cos α) (sin α)*gauge α p.vertices θ ≤ p.length

theorem curved_lower_of_sweep_and_ordinary {α : ℝ} (ha : ValidAngle α)
    (sweep : NormalSweepAt α) (ordinary : OrdinaryOrderAt α) :
    ∀ γ : Path, γ.length < candidateLength α → ∃ θ t, FitsInterior α θ t γ.trace := by
  let c := cos α
  let s := sin α
  let w := W c s
  obtain ⟨_,_,hw,_,hsw,hlen⟩ := weight_and_length ha
  change 0 < w at hw
  change s*w ≤ 2 at hsw
  change candidateLength α = 2*s*c*w at hlen
  obtain ⟨_,_,hl,hr⟩ := interval_cosine ha
  have hα : 0 < α ∧ α < π/2 := (valid_angle_bounds ha).2.2
  obtain ⟨hs,hc⟩ := sin_cos_pos hα
  change 0 < c at hc
  change 0 < s at hs
  have poly (p : Polygon) : ∃ θ, gauge α p.vertices θ ≤ (1/w)*p.length := by
    have cv (g : ℝ) (hg : w*g ≤ p.length) : g ≤ (1/w)*p.length := by
      rw [one_div,inv_mul_eq_div]
      exact (le_div_iff₀ hw).mpr (mul_comm g w ▸ hg)
    by_cases hp : p.collinear
    · obtain ⟨θ,hθ⟩ := segment_bound hα p hp
      refine ⟨θ,cv _ ?_⟩
      have hcoef : w*(2*s*c) ≤ 1 := by
        change cos α < 0.195 at hr
        dsimp [c,s] at *
        nlinarith only [mul_le_mul_of_nonneg_right hsw hc.le,hr]
      exact (mul_le_mul_of_nonneg_left hθ hw.le).trans (by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcoef p.length_nonneg)
    · obtain ⟨q,φ,hq,he,⟨frame⟩⟩ := sweep p hp
      suffices h : ∃ θ, w*gauge α q.vertices θ ≤ q.length by
        obtain ⟨θ,ht⟩ := h
        exact ⟨θ+φ,he θ ▸ cv _ (ht.trans hq)⟩
      by_cases hg : frame.toSevenContacts.grouped
      · exact ordinary q frame hg
      · have htest := ungrouped_bound frame.toSevenContacts hl.le hr.le hs hg
        have hsmall : ∀ z : ℝ, z ≤ (99/100)*(s/2)*q.length → w*z ≤ q.length := by
          intro z hz
          have ha₁ := mul_le_mul_of_nonneg_left hz hw.le
          have ha₂ := mul_le_mul_of_nonneg_right hsw q.length_nonneg
          nlinarith only [ha₁,ha₂,q.length_nonneg]
        rcases choose_three _ _ _ _ htest with h|h|h
        exacts [⟨_,hsmall _ h⟩,⟨_,hsmall _ h⟩,⟨_,hsmall _ h⟩]
  intro γ hγ
  obtain ⟨θ,hθ⟩ := polygonal_transfer hc.le (by positivity : 0 ≤ 1/w) poly γ
  refine ⟨θ,(interior_fit_iff hα γ.trace_nonempty γ.trace_compact θ).mpr ?_⟩
  rw [one_div,inv_mul_eq_div] at hθ
  exact hθ.trans_lt ((div_lt_iff₀ hw).mpr (hlen ▸ hγ))

end Curved
end CurvedProof
end

section


namespace CurvedProof.Curved
open Real
open CurvedProof.Algebra

theorem small_rectangle {α : ℝ} (ha : ValidAngle α) :
    let c := cos α; let s := sin α
    let B := tangentX c + (IR c s).1
    let H₀ := -(IP c s).2+c*w c s
    0 < d0 c s ∧ d0 c s < 1 ∧ euclideanNorm (IP c s-(0,d0 c s)) < 1 ∧
    0 ≤ B ∧ B < 0.84 ∧ 0 ≤ H₀ ∧ H₀ < 0.53 ∧ B^2+H₀^2 < 1973/2000 := by
  let c := cos α
  let s := sin α
  obtain ⟨_,_,hl,hr⟩ := interval_cosine ha
  change 0.173 < c at hl
  change c < 0.195 at hr
  obtain ⟨hslow,hv,hH,hD,hJ,hJup,hFlo,hF⟩ := coarse_parameters ha
  change 0.98 < s at hslow
  change 0 < V c at hv
  change 1.75 < H c at hH
  change 3.25 < D c at hD
  change 0 < J c at hJ
  change J c < 1/3 at hJup
  change -(1/9) < F c at hFlo
  change F c ≤ 0 at hF
  have smax : s ≤ 1 := sin_le_one _
  have hc : 0<c := by linarith
  have hs : 0<s := by linarith
  have hD' : 0<D c := by linarith
  have unit : s^2=1-c^2 := by dsimp [s,c]; linarith [sin_sq_add_cos_sq α]
  have e := weight_identities unit hc.ne' hs.ne' hv.ne' (by linarith : H c ≠ 0) hD'.ne'
  have e₈ := (disk_identities unit hc.ne' hs.ne' hv.ne' (by linarith : H c ≠ 0) hD'.ne').1
  have jhigh : J c < 0.333334 := by linarith
  have fhigh : -F c < 0.111112 := by linarith
  have fpos := neg_nonneg.mpr hF
  have vv : V c ≤ 1 := by dsimp [V]; nlinarith [sq_nonneg c]
  have u₁ : 0 < 1+2*c-4*c^2 := by dyadic_interval +kernel [prec := 18]
  have u₂ : 0 < 2-c-2*c^2 := by dyadic_interval +kernel [prec := 18]
  have hd : 0 < d0 c s := by rw [e.bottom]; positivity
  have hw : 0 < w c s := by rw [e.atom]; positivity
  have hiy : (IP c s).2 ≤ 0 := by
    rw [e.iy]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_pos hs u₂).le hF) (mul_pos hc hD').le
  have hsigd : 0 < 8*c-8*c^3-1 := by dyadic_interval +kernel [prec := 18]
  have hrad : euclideanNorm (IP c s-(0,d0 c s)) < 1 := by
    have pos := mul_pos (sq_pos_of_pos hw) hsigd
    by_contra! contra
    nlinarith only [e₈,pos,mul_self_le_mul_self (by norm_num) contra]
  have hd' : d0 c s < 1 := by
    have hz := norm_sq (IP c s-(0,d0 c s))
    simp only [Prod.fst_sub,Prod.snd_sub,sub_zero] at hz
    by_contra! contra
    have high := mul_self_le_mul_self (show (0:ℝ)≤1 by norm_num)
      (show 1 ≤ d0 c s-(IP c s).2 by linarith)
    have low := mul_self_lt_mul_self (euclideanNorm_nonneg _) hrad
    nlinarith only [hz,high,low,sq_nonneg (IP c s).1]
  have rx₀ : 0 ≤ (IR c s).1 := by rw [e.rx]; positivity
  have hprod := mul_le_mul hl.le hD.le (by norm_num : (0:ℝ) ≤ 3.25) hc.le
  have sqone : s^2 ≤ 1 := by nlinarith only [mul_self_le_mul_self hs.le smax]
  have hquad : 1+2*c-4*c^2 ≤ 1.4 := by dyadic_interval +kernel [prec := 18]
  have rx₁ : (IR c s).1 < 0.28 := by
    rw [e.rx,div_lt_iff₀ (mul_pos hc hD')]
    have e₁ := mul_le_mul sqone hquad u₁.le (by norm_num : (0:ℝ) ≤ 1)
    have e₂ := mul_le_mul e₁ fhigh.le fpos (by norm_num : (0:ℝ) ≤ 1*1.4)
    linarith only [e₂,hprod]
  have iy₁ : -(IP c s).2 < 0.4 := by
    rw [e.iy,← neg_div,div_lt_iff₀ (mul_pos hc hD')]
    have e₁ := mul_le_mul smax (show 2-c-2*c^2 ≤ 2 by nlinarith [sq_nonneg c]) u₂.le (by norm_num : (0:ℝ) ≤ 1)
    have e₂ := mul_le_mul e₁ fhigh.le fpos (by norm_num : (0:ℝ) ≤ 1*2)
    linarith only [e₂,hprod]
  have w₂ : w c s < 2/3 := by
    rw [e.atom,div_lt_iff₀ (mul_pos (mul_pos hc hs) hD')]
    have := mul_le_mul_of_nonneg_right vv hJ.le
    have hdmin := mul_le_mul hslow.le hprod (by norm_num : (0:ℝ) ≤ 0.173*3.25) hs.le
    linarith
  have bpos : 0 < tangentX c := by unfold tangentX; dyadic_interval +kernel [prec := 18]
  have bmax : tangentX c < 0.56 := by unfold tangentX; dyadic_interval +kernel [prec := 18,binSplit := 2]
  let B := tangentX c+(IR c s).1
  let H₀ := -(IP c s).2+c*w c s
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB' : B < 0.84 := by dsimp [B]; linarith
  have hH₀ : 0 ≤ H₀ := add_nonneg (neg_nonneg.mpr hiy) (mul_pos hc hw).le
  have hH₀' : H₀ < 0.53 := by
    dsimp [H₀]
    linarith only [iy₁,mul_lt_mul hr w₂.le hw (by norm_num : (0:ℝ) ≤ 0.195)]
  refine ⟨hd,hd',hrad,hB,hB',hH₀,hH₀',?_⟩
  change B^2+H₀^2 < _
  nlinarith only [mul_self_lt_mul_self hB hB',mul_self_lt_mul_self hH₀ hH₀']

def topArcTest (α z : ℝ) :=
  let q := 7*(π/2-α)
  (-cos q)*cos z+(1/(2*cos α)-sin q)*sin z

private theorem seven_trig (α : ℝ) :
    let c := cos α; let s := sin α; let q := 7*(π/2-α)
    cos q = s*(1-24*c^2+80*c^4-64*c^6) ∧
    sin q = 7*c-56*c^3+112*c^5-64*c^7 := by
  dsimp only
  have unit := sin_sq_add_cos_sq α
  have hseven (x : ℝ) : 7*x=(((x+x)+(x+x))+(x+x))+x := by ring
  rw [hseven]
  simp only [cos_add,sin_add,cos_pi_div_two_sub,sin_pi_div_two_sub]
  constructor <;> grobner

theorem top_arc_negative {α z : ℝ} (ha : ValidAngle α)
    (hz : 0 ≤ z) (hz' : z ≤ arcAngle (cos α) (sin α)) : topArcTest α z < 0 := by
  let c := cos α
  let s := sin α
  let δ := arcAngle c s
  let q := 7*(π/2-α)
  have hb := valid_angle_bounds ha
  obtain ⟨_,_,hl,hr⟩ := interval_cosine ha
  change 0.173 < c at hl
  change c < 0.195 at hr
  have hc : 0<c := by linarith
  obtain ⟨hslo,hv,hH,hD,_⟩ := coarse_parameters ha
  change 0 < V c at hv
  change 1.75 < H c at hH
  change 3.25 < D c at hD
  have hs : 0<s := by dsimp [s]; linarith
  have hd : 0<D c := by linarith
  have hu : s^2=1-c^2 := by dsimp [s,c]; linarith [sin_sq_add_cos_sq α]
  obtain ⟨hcos,hsin⟩ := angle_coordinates hu hv.ne' (by linarith : H c ≠ 0) hd.ne'
  obtain ⟨co,si⟩ := seven_trig α
  change cos q = s*(1-24*c^2+80*c^4-64*c^6) at co
  change sin q = 7*c-56*c^3+112*c^5-64*c^7 at si
  have he : topArcTest α δ = (-2*s*(4*c^2-2*c-1)/(c*D c))*R c := by
    change -cos q*cos (arcAngle c s)+(1/(2*c)-sin q)*sin (arcAngle c s)=_
    rw [co,si,hcos,hsin]
    field_simp [hc.ne',hd.ne']
    simp only [R,F,H]
    grobner
  have hR : R c < 0 := by unfold R; dyadic_interval +kernel [prec := 20,binSplit := 5]
  have hh : 4*c^2-2*c-1 < 0 := by dyadic_interval +kernel [prec := 18]
  have hfac : 0 < -2*s*(4*c^2-2*c-1)/(c*D c) :=
    div_pos (mul_pos_of_neg_of_neg (by linarith) hh) (mul_pos hc hd)
  have hend : topArcTest α δ < 0 := he ▸ mul_neg_of_pos_of_neg hfac hR
  have Hq : 0 < cos q := cos_pos_of_mem_Ioo (by
    unfold q; constructor <;> linarith [hb.1,hb.2.2.2,pi_pos])
  have Hk : 0 < 1/(2*c)-sin q := by
    have h : 1 < 1/(2*c) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith [sin_le_one q]
  have hδ := (positive_parameters ha).2.2.2
  change δ < 0.128 at hδ
  change z ≤ δ at hz'
  have coMono := cos_le_cos_of_nonneg_of_le_pi hz (show δ ≤ π by linarith [pi_gt_three]) hz'
  have siMono := sin_le_sin_of_le_of_le_pi_div_two (show -(π/2) ≤ z by linarith [pi_pos])
    (show δ ≤ π/2 by linarith [pi_gt_three]) hz'
  change -cos q*cos z+(1/(2*c)-sin q)*sin z < 0
  change -cos q*cos δ+(1/(2*c)-sin q)*sin δ < 0 at hend
  linarith only [hend,mul_le_mul_of_nonneg_left coMono Hq.le,mul_le_mul_of_nonneg_left siMono Hk.le]

end CurvedProof.Curved
end

section
namespace CurvedProof.Curved
open Real

def clip (x : ℝ) := max 0 (min x 1)

theorem clip_mono : Monotone clip := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
theorem clip_nonneg (x : ℝ) : 0 ≤ clip x := le_max_left ..
theorem clip_le_one (x : ℝ) : clip x ≤ 1 := max_le (by norm_num) (min_le_right ..)

def mirror (x : Point) : Point := (-x.1,x.2)

def arm (c s u : ℝ) : Point :=
  P + (straight c s*clip u) • uP c s +
  radius c s • (rotate (-arcAngle c s*clip (u-1)) (Jturn (uP c s)) - Jturn (uP c s)) +
  (straight c s*clip (u-2)) • uT c s

def walk (c s t : ℝ) : Point :=
  (2*c) • (arm c s (6*t) + mirror (arm c s (6*(1-t))) - T c s)

theorem walk_continuous (c s : ℝ) : Continuous (walk c s) := by
  unfold walk arm mirror clip rotate
  fun_prop

def curve (α : ℝ) : Curve :=
  ⟨fun t => walk (cos α) (sin α) t,
    (walk_continuous _ _).comp continuous_subtype_val⟩

private theorem undo_turn (x : Point) (θ : ℝ) :
    rotate (-θ) (Jturn (rotate θ x)) = Jturn x := by
  ext <;> simp [rotate,Jturn] <;> first
    | linear_combination -x.2*(cos_sq_add_sin_sq θ)
    | linear_combination x.1*(cos_sq_add_sin_sq θ)

theorem arm_start {c s u : ℝ} (hu : u ≤ 0) : arm c s u = P := by
  have h₀ (x : ℝ) (hx : x ≤ 0) : clip x = 0 := max_eq_left ((min_le_left _ _).trans hx)
  simp [arm,h₀ _ hu,h₀ (u-1) (by linarith),h₀ (u-2) (by linarith),rotate]

theorem arm_end {α u : ℝ} (ha : ValidAngle α) (hu : 3 ≤ u) :
    arm (cos α) (sin α) u = T (cos α) (sin α) := by
  let c := cos α
  let s := sin α
  have h₁ (x : ℝ) (hx : 1 ≤ x) : clip x = 1 := by simp [clip,min_eq_right hx]
  obtain ⟨_,_,hP,hT⟩ := tangent_junctions ha
  change P+straight c s • uP c s = center c s + radius c s • Jturn (uP c s) at hP
  change T c s - straight c s • uT c s = center c s + radius c s • Jturn (uT c s) at hT
  change arm c s u=T c s
  rw [arm,h₁ u (by linarith),h₁ (u-1) (by linarith),h₁ (u-2) (by linarith)]
  simp only [mul_one,hP,show rotate (-(arcAngle c s)) (Jturn (uP c s)) = Jturn (uT c s) from undo_turn _ _, smul_sub]
  abel_nf at hT ⊢
  linear_combination (norm := abel) -hT

theorem norm_smul (k : ℝ) (x : Point) : euclideanNorm (k • x) = |k| * euclideanNorm x := by
  unfold euclideanNorm
  change sqrt ((k*x.1)^2+(k*x.2)^2)=_
  rw [show (k*x.1)^2+(k*x.2)^2=k^2*(x.1^2+x.2^2) by ring,
    sqrt_mul (sq_nonneg k),sqrt_sq_eq_abs]

theorem rotation_chord (x y : ℝ) (u : Point) :
    euclideanDist (rotate x u) (rotate y u) =
      2*|sin ((x-y)/2)| * euclideanNorm u := by
  apply (sq_eq_sq₀ (euclideanNorm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (euclideanNorm_nonneg _))).mp
  rw [norm_sq,mul_pow,mul_pow,sq_abs,norm_sq]
  have h : 2*sin ((x-y)/2)^2 = 1-(cos x*cos y+sin x*sin y) := by
    have := cos_two_mul_eq_one_sub ((x-y)/2)
    rw [show 2*((x-y)/2) = x-y by ring,cos_sub] at this
    linarith
  dsimp [rotate]
  linear_combination (u.1^2+u.2^2)*
    (cos_sq_add_sin_sq x + cos_sq_add_sin_sq y - 2*h)

theorem clip_add_bound (c s u v : ℝ) (huv : u ≤ v)
    (hℓ : 0 ≤ straight c s) (hr : 0 ≤ radius c s) (hδ : 0 ≤ arcAngle c s)
    (huP : euclideanNorm (uP c s) = 1) (huT : euclideanNorm (uT c s) = 1) :
    let cost x := straight c s*clip x + radius c s*arcAngle c s*clip (x-1) + straight c s*clip (x-2)
    euclideanDist (arm c s v) (arm c s u) ≤ cost v-cost u := by
  dsimp only
  let ℓ := straight c s
  let r := radius c s
  let δ := arcAngle c s
  let n := Jturn (uP c s)
  have hn : euclideanNorm n = 1 := by
    change euclideanNorm (Jturn (uP c s)) = 1
    rw [← huP]
    simp [euclideanNorm,Jturn,add_comm]
  let L := (ℓ*(clip v-clip u)) • uP c s
  let M := r • (rotate (-(δ*clip (v-1))) n - rotate (-(δ*clip (u-1))) n)
  let R := (ℓ*(clip (v-2)-clip (u-2))) • uT c s
  have hlo (i : ℝ) := clip_mono (show u-i ≤ v-i by linarith)
  have hL : euclideanNorm L = ℓ*(clip v-clip u) := by
    dsimp only [L]
    rw [norm_smul,huP,mul_one,abs_of_nonneg (mul_nonneg hℓ (sub_nonneg.mpr (clip_mono huv)))]
  have hR : euclideanNorm R = ℓ*(clip (v-2)-clip (u-2)) := by
    dsimp only [R]
    rw [norm_smul,huT,mul_one,abs_of_nonneg (mul_nonneg hℓ (sub_nonneg.mpr (hlo 2)))]
  have hM : euclideanNorm M ≤ r*δ*(clip (v-1)-clip (u-1)) := by
    dsimp only [M]
    rw [norm_smul,abs_of_nonneg hr]
    change r*euclideanDist (rotate _ n) (rotate _ n) ≤ _
    rw [rotation_chord,hn,mul_one]
    have hneg : (-(δ*clip (v-1))- -(δ*clip (u-1)))/2 ≤ 0 := by
      nlinarith only [mul_le_mul_of_nonneg_left (hlo 1) hδ]
    have hsin' := @abs_sin_le_abs ((-(δ*clip (v-1))- -(δ*clip (u-1)))/2)
    rw [abs_of_nonpos hneg] at hsin'
    linarith only [mul_le_mul_of_nonneg_left hsin' hr]
  have he : arm c s v - arm c s u = L+M+R := by
    dsimp [arm,L,M,R,n,ℓ,r,δ]
    simp only [neg_mul, mul_sub,sub_smul,smul_sub]
    abel
  rw [euclideanDist,he]
  have h := (euclideanNorm_triangle (L+M) R).trans (add_le_add_left (euclideanNorm_triangle L M) _)
  dsimp only [ℓ,r,δ] at hL hM hR
  linarith only [h,hL,hM,hR]

end CurvedProof.Curved
end

section


namespace CurvedProof.Curved
open Real Set

def armCost (c s u : ℝ) :=
  straight c s*clip u + radius c s*arcAngle c s*clip (u-1) + straight c s*clip (u-2)

theorem mirror_dist (x y : Point) :
    euclideanDist (mirror x) (mirror y) = euclideanDist x y := by
  simp only [euclideanDist,euclideanNorm,mirror,Prod.fst_sub,Prod.snd_sub]
  congr 1
  ring

theorem walk_left {α u : ℝ} (ha : ValidAngle α) (hu : u ≤ 3) :
    walk (cos α) (sin α) (u/6) = (2*cos α) • arm (cos α) (sin α) u := by
  rw [walk,show 6*(u/6)=u by ring,arm_end ha (show 3 ≤ 6*(1-u/6) by linarith)]
  simp [mirror,T]

theorem walk_right {α u : ℝ} (ha : ValidAngle α) (hu : u ≤ 3) :
    walk (cos α) (sin α) ((6-u)/6) = (2*cos α) • mirror (arm (cos α) (sin α) u) := by
  rw [walk,show 6*(1-(6-u)/6)=u by ring,arm_end ha (show 3 ≤ 6*((6-u)/6) by linarith)]
  simp

theorem chordSum_upper {α : ℝ} (ha : ValidAngle α) (p : Subdivision) :
    chordSum (curve α) p ≤ candidateLength α := by
  let c := cos α
  let s := sin α
  have ⟨hs,hc⟩ := sin_cos_pos (valid_angle_bounds ha).2.2
  change 0 < c at hc
  change 0 < s at hs
  obtain ⟨hℓ,_,hδ,_⟩ := positive_parameters ha
  change 0 < straight c s at hℓ
  change 0 ≤ arcAngle c s at hδ
  have hr : 0 ≤ radius c s := (div_pos hs (mul_pos (by norm_num) hc)).le
  obtain ⟨hT,hP,_,_⟩ := tangent_junctions ha
  let f := armCost c s
  let g (t : ℝ) := f (6*t) - f (6*(1-t))
  let τ (i : Fin (p.n+1)) := g (p.time i)
  let A := arm c s
  have piece (u v : ℝ) (h : u ≤ v) : euclideanDist (A v) (A u) ≤ f v - f u :=
    clip_add_bound c s u v h hℓ.le hr hδ hP hT
  have step (u v : Time) (h : u ≤ v) :
      euclideanDist (curve α v) (curve α u) ≤ (2*c)*(g v-g u) := by
    have huv : (u:ℝ) ≤ (v:ℝ) := h
    let x := A (6*(v:ℝ)) - A (6*(u:ℝ))
    let y := mirror (A (6*(1-(v:ℝ)))) - mirror (A (6*(1-(u:ℝ))))
    have he : curve α v - curve α u = (2*c) • (x+y) := by
      change (2*c) • (A (6*(v:ℝ)) + mirror (A (6*(1-(v:ℝ)))) - T c s) -
        (2*c) • (A (6*(u:ℝ)) + mirror (A (6*(1-(u:ℝ)))) - T c s) = _
      rw [← smul_sub]
      congr 1
      dsimp [x,y,A,c,s]
      abel
    rw [euclideanDist,he,norm_smul,abs_of_nonneg (show 0 ≤ 2*c by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hx := piece (6*(u:ℝ)) (6*(v:ℝ)) (by linarith)
    have hy := piece (6*(1-(v:ℝ))) (6*(1-(u:ℝ))) (by linarith)
    have hy' : euclideanNorm y = euclideanDist (A (6*(1-(u:ℝ)))) (A (6*(1-(v:ℝ)))) :=
      (mirror_dist _ _).trans (chord_symmetric _ _)
    change euclideanNorm x ≤ _ at hx
    dsimp only [g]
    linarith only [euclideanNorm_triangle x y,hx,hy',hy]
  have tel : ∑ i : Fin p.n, (τ i.succ - τ i.castSucc) = τ (Fin.last p.n)-τ 0 := by
    rw [Finset.sum_sub_distrib]
    linarith only [Fin.sum_univ_succ τ,Fin.sum_univ_castSucc τ]
  let cap := 2*straight c s+radius c s*arcAngle c s
  have ran (u : ℝ) : 0 ≤ f u ∧ f u ≤ cap := by
    dsimp [f,armCost,cap]
    constructor
    · exact add_nonneg (add_nonneg (mul_nonneg hℓ.le (clip_nonneg _))
        (mul_nonneg (mul_nonneg hr hδ) (clip_nonneg _))) (mul_nonneg hℓ.le (clip_nonneg _))
    · linarith only [mul_le_mul_of_nonneg_left (clip_le_one u) hℓ.le,
        mul_le_mul_of_nonneg_left (clip_le_one (u-1)) (mul_nonneg hr hδ),
        mul_le_mul_of_nonneg_left (clip_le_one (u-2)) hℓ.le]
  have lim (u : ℝ) : -cap ≤ g u ∧ g u ≤ cap := by
    dsimp only [g]
    constructor <;> linarith only [(ran (6*u)).1,(ran (6*u)).2,
      (ran (6*(1-u))).1,(ran (6*(1-u))).2]
  calc
    _ ≤ ∑ i : Fin p.n, (2*c)*(τ i.succ-τ i.castSucc) :=
      Finset.sum_le_sum fun i _ => step _ _ (p.ordered (Fin.castSucc_le_succ i))
    _ = (2*c)*(τ (Fin.last p.n)-τ 0) := by rw [← Finset.mul_sum,tel]
    _ ≤ (2*c)*(2*cap) := mul_le_mul_of_nonneg_left
      (by dsimp only [τ]; linarith only [(lim (p.time (Fin.last p.n))).2,(lim (p.time 0)).1]) (by positivity)
    _ = candidateLength α := by
      change 2*c*(2*(2*straight c s+s/(2*c)*arcAngle c s)) = 8*c*straight c s+2*s*arcAngle c s
      field_simp [hc.ne']
      ring

def path (α : ℝ) (ha : ValidAngle α) : Path :=
  ⟨curve α,⟨candidateLength α,fun _ ⟨p,hp⟩ => hp ▸ chordSum_upper ha p⟩⟩

theorem path_length_le {α : ℝ} (ha : ValidAngle α) : (path α ha).length ≤ candidateLength α :=
  csSup_le ⟨0,zero_mem_chordSums _⟩ (fun _ ⟨p,hp⟩ => hp ▸ chordSum_upper ha p)

end CurvedProof.Curved
end

section


namespace CurvedProof.Curved
open Real Finset
open Filter

private theorem clip_lo {x : ℝ} (h : x ≤ 0) : clip x = 0 := max_eq_left ((min_le_left ..).trans h)
private theorem clip_hi {x : ℝ} (h : 1 ≤ x) : clip x = 1 := by simp [clip,min_eq_right h]
private theorem clip_mid {x : ℝ} (h : x ∈ Set.Icc 0 1) : clip x = x := by
  simp [clip,min_eq_left h.2,max_eq_right h.1]

theorem arm_first (c s : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    arm c s x = P + (straight c s*x) • uP c s := by
  simp [arm,clip_mid hx,clip_lo (show x-1 ≤ 0 by linarith [hx.2]),
    clip_lo (show x-2 ≤ 0 by linarith [hx.2]),rotate]

theorem arm_middle {α x : ℝ} (ha : ValidAngle α) (hx : x ∈ Set.Icc 0 1) :
    let c := cos α; let s := sin α
    arm c s (1+x) = center c s + radius c s • rotate (-arcAngle c s*x) (Jturn (uP c s)) := by
  dsimp only
  obtain ⟨_,_,hp,_⟩ := tangent_junctions ha
  simp only [arm,clip_hi (show 1 ≤ 1+x by linarith [hx.1]),show 1+x-1=x by ring,
    clip_mid hx,clip_lo (show 1+x-2 ≤ 0 by linarith [hx.2]),mul_one,mul_zero,zero_smul,
    add_zero,hp,smul_sub]
  abel

theorem arm_last (c s : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    arm c s (2+x) = arm c s 2 + (straight c s*x) • uT c s := by
  simp only [arm,clip_hi (show 1 ≤ 2+x by linarith [hx.1]),
    clip_hi (show 1 ≤ 2+x-1 by linarith [hx.1]),show 2+x-2=x by ring,clip_mid hx,
    clip_hi (show (1:ℝ) ≤ 2 by norm_num),clip_hi (show (1:ℝ) ≤ 2-1 by norm_num),
    clip_lo (show (2:ℝ)-2 ≤ 0 by norm_num),mul_zero,zero_smul,add_zero]

theorem dist_scaled (k : ℝ) (a b : Point) :
    euclideanDist (k • a) (k • b) = |k| * euclideanDist a b := by
  simp only [euclideanDist,← smul_sub,norm_smul]

private theorem straight_dist (o u : Point) {k x y : ℝ} (hu : euclideanNorm u=1)
    (hk : 0 ≤ k) (h : x ≤ y) :
    euclideanDist (o+(k*y) • u) (o+(k*x) • u) = k*(y-x) := by
  rw [euclideanDist,add_sub_add_left_eq_sub,← sub_smul,← mul_sub,norm_smul,hu,mul_one,
    abs_of_nonneg (mul_nonneg hk (sub_nonneg.mpr h))]

theorem arm_chords {α x y : ℝ} (ha : ValidAngle α) (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) (hxy : x ≤ y) :
    let c := cos α; let s := sin α; let l := straight c s; let r := radius c s; let δ := arcAngle c s
    euclideanDist (arm c s y) (arm c s x) = l*(y-x) ∧
    euclideanDist (arm c s (1+y)) (arm c s (1+x)) = 2*r*|sin (δ*(y-x)/2)| ∧
    euclideanDist (arm c s (2+y)) (arm c s (2+x)) = l*(y-x) := by
  dsimp only
  obtain ⟨ht,hp,_,_⟩ := tangent_junctions ha
  have hl := (positive_parameters ha).1.le
  obtain ⟨hs,hc⟩ := sin_cos_pos (valid_angle_bounds ha).2.2
  have hr : 0 ≤ radius (cos α) (sin α) := (div_pos hs (mul_pos (by norm_num) hc)).le
  refine ⟨?_,?_,?_⟩
  · rw [arm_first _ _ hx,arm_first _ _ hy,straight_dist _ _ hp hl hxy]
  · rw [arm_middle ha hx,arm_middle ha hy]
    change euclideanNorm ((_+_)-(_+_)) = _
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,abs_of_nonneg hr]
    change _*euclideanDist (rotate _ _) (rotate _ _) = _
    rw [rotation_chord,show ∀ v : Point, euclideanNorm (Jturn v) = euclideanNorm v by
      intro v; simp [euclideanNorm,Jturn,add_comm],hp,mul_one]
    let δ := arcAngle (cos α) (sin α)
    change _*(2*|sin ((-δ*y- -δ*x)/2)|) = _*(|sin (δ*(y-x)/2)|)
    rw [show (-δ*y- -δ*x)/2 = -(δ*(y-x)/2) by ring,sin_neg,abs_neg]
    ring
  · rw [arm_last _ _ hx,arm_last _ _ hy,straight_dist _ _ ht hl hxy]

def uniformSubdivision (n : ℕ) (hn : 0 < n) : Subdivision where
  n := 6*n
  time i := ⟨(i.val:ℝ)/n/6, by
    have h : (i.val:ℝ) ≤ 6*(n:ℝ) := by exact_mod_cast (show i.val ≤ 6*n by omega)
    constructor
    · positivity
    · apply (div_le_iff₀ (by norm_num : (0:ℝ)<6)).mpr
      apply (div_le_iff₀ (by exact_mod_cast hn : 0<(n:ℝ))).mpr
      linarith⟩
  ordered := by
    intro i j hij
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast (show i.val ≤ j.val from hij))
        (Nat.cast_nonneg n)) (by norm_num)

private theorem six_blocks (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (6*n), f k = ∑ j ∈ range 6, ∑ i ∈ range n, f (j*n+i) := by
  suffices h : ∀ m, ∑ k ∈ range (m*n), f k = ∑ j ∈ range m, ∑ i ∈ range n, f (j*n+i) from h 6
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

private theorem walk_chords {α x y : ℝ} (ha : ValidAngle α) (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) (hxy : x ≤ y) (j : ℕ) (hj : j < 6) :
    let c := cos α; let s := sin α; let δ := arcAngle c s
    euclideanDist (walk c s ((j+y)/6)) (walk c s ((j+x)/6)) =
      (2*c)*(if j=1 ∨ j=4 then 2*radius c s*|sin (δ*(y-x)/2)| else straight c s*(y-x)) := by
  dsimp only
  have hc := (sin_cos_pos (valid_angle_bounds ha).2.2).2
  have h₁ := arm_chords ha hx hy hxy
  have hr {z : ℝ} (hz : z ∈ Set.Icc 0 1) : 1-z ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hz.2],by linarith [hz.1]⟩
  have h₂ := arm_chords ha (hr hy) (hr hx) (show 1-y ≤ 1-x by linarith)
  dsimp only at h₁ h₂
  rw [show 1-x-(1-y)=y-x by ring] at h₂
  have left (a : ℝ) (h : a ≤ 3) := walk_left ha h
  have right (a : ℝ) (h : 3 ≤ a) :
      walk (cos α) (sin α) (a/6) = (2*cos α) • mirror (arm (cos α) (sin α) (6-a)) := by
    convert walk_right ha (show 6-a ≤ 3 by linarith) using 2; ring
  interval_cases j <;> norm_num only [Nat.cast_zero,Nat.cast_ofNat,zero_add,
    true_or,or_true,false_or,ite_true,ite_false] <;>
    first
    | rw [left _ (by linarith [hy.2]),left _ (by linarith [hx.2]),
        dist_scaled,abs_of_nonneg (by positivity),h₁.1]
    | rw [left _ (by linarith [hy.2]),left _ (by linarith [hx.2]),
        dist_scaled,abs_of_nonneg (by positivity),h₁.2.1]
    | rw [left _ (by linarith [hy.2]),left _ (by linarith [hx.2]),
        dist_scaled,abs_of_nonneg (by positivity),h₁.2.2]
    | rw [right _ (by linarith [hy.1]),right _ (by linarith [hx.1]),dist_scaled,
        abs_of_nonneg (by positivity),mirror_dist,chord_symmetric]
  all_goals
    first
    | simpa only [show ∀ z : ℝ, 6-(3+z)=2+(1-z) by intro z; ring] using congrArg (fun t => 2*cos α*t) h₂.2.2
    | simpa only [show ∀ z : ℝ, 6-(4+z)=1+(1-z) by intro z; ring] using congrArg (fun t => 2*cos α*t) h₂.2.1
    | simpa only [show ∀ z : ℝ, 6-(5+z)=1-z by intro z; ring] using congrArg (fun t => 2*cos α*t) h₂.1

theorem mesh_chordSum {α : ℝ} (ha : ValidAngle α) (n : ℕ) (hn : 0 < n) :
    let c := cos α; let s := sin α
    chordSum (curve α) (uniformSubdivision n hn) =
      (2*c)*(4*straight c s+2*radius c s*arcAngle c s*|sinc (arcAngle c s/(2*n))|) := by
  dsimp only
  let c := cos α
  let s := sin α
  let δ := arcAngle c s
  let f (k : ℕ) := euclideanDist (walk c s (((k:ℝ)+1)/n/6)) (walk c s ((k:ℝ)/n/6))
  let A := 2*radius c s*|sin (δ/(2*n))|
  let B := straight c s/n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb (j : ℕ) (hj : j < 6) (i : ℕ) (hi : i < n) :
      f (j*n+i) = 2*c*(if j=1 ∨ j=4 then A else B) := by
    let x := (i:ℝ)/n
    let y := ((i:ℝ)+1)/n
    have hy₁ : y ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast (show i+1 ≤ n by omega))
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hxy : x ≤ y := div_le_div_of_nonneg_right (by linarith) hn'.le
    have h := walk_chords ha ⟨hx,hxy.trans hy₁⟩ ⟨hx.trans hxy,hy₁⟩ hxy j hj
    change euclideanDist (walk c s ((j+y)/6)) (walk c s ((j+x)/6)) =
      (2*c)*(if j=1 ∨ j=4 then 2*radius c s*|sin (δ*(y-x)/2)| else straight c s*(y-x)) at h
    have h₁ : (((j*n+i:ℕ):ℝ)+1)/n=(j:ℝ)+y := by dsimp [y]; push_cast; field_simp; ring
    have h₂ : ((j*n+i:ℕ):ℝ)/n=(j:ℝ)+x := by dsimp [x]; push_cast; field_simp
    have dy : y-x=1/(n:ℝ) := by dsimp [x,y]; ring
    unfold f
    rw [h₁,h₂,h,dy,show δ*(1/(n:ℝ))/2=δ/(2*n) by ring,
      show straight c s*(1/(n:ℝ))=B by dsimp [B]; ring]
  have block (j : ℕ) (hj : j < 6) : ∑ i ∈ range n, f (j*n+i) =
      (n:ℝ)*(2*c*(if j=1 ∨ j=4 then A else B)) := by
    rw [sum_congr rfl (fun i hi => hb j hj i (mem_range.mp hi))]
    simp
  have initial : chordSum (curve α) (uniformSubdivision n hn) = ∑ k ∈ range (6*n), f k := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    change euclideanDist (walk c s (((i.val+1:ℕ):ℝ)/n/6)) _ = f i.val
    simp only [f,Nat.cast_add_one]
    rfl
  rw [initial,six_blocks,sum_congr rfl (fun j hj => block j (mem_range.mp hj))]
  have hδ : 0 ≤ δ := (positive_parameters ha).2.2.1
  have hx : 0 ≤ δ/(2*(n:ℝ)) := by positivity
  have sin_sinc (x : ℝ) : sin x = x*sinc x := by
    by_cases hz : x=0
    · simp [hz]
    · rw [sinc_of_ne_zero hz]; field_simp
  dsimp [A,B]
  rw [sin_sinc,abs_mul,abs_of_nonneg hx]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  norm_num
  change _ = (2*c)*(4*straight c s+2*radius c s*δ*|sinc (δ/(2*n))|)
  field_simp [hn'.ne']
  ring

theorem path_length {α : ℝ} (ha : ValidAngle α) :
    (path α ha).length = candidateLength α := by
  apply le_antisymm (path_length_le ha)
  let c := cos α
  let s := sin α
  let δ := arcAngle c s
  let f (n : ℕ) := (2*c)*(4*straight c s+2*radius c s*δ*|sinc (δ/(2*((n:ℝ)+1)))|)
  have hb (n : ℕ) : f n ≤ (path α ha).length := by
    have h := (path α ha).chordSum_le_length (uniformSubdivision (n+1) (by omega))
    change chordSum (curve α) _ ≤ _ at h
    rw [mesh_chordSum ha, Nat.cast_add_one] at h
    exact h
  have h₀ : Filter.Tendsto (fun n : ℕ => δ/(2*((n:ℝ)+1))) Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := δ/2)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [mul_zero,show ∀ n : ℕ, δ/2*(1/((n:ℝ)+1))=δ/(2*((n:ℝ)+1)) by intro n; rw [div_mul_eq_div_div]; ring] using h
  have h₁ := (continuous_sinc.continuousAt.tendsto.comp h₀).abs
  simp only [sinc_zero,abs_one] at h₁
  have hlim : Filter.Tendsto f Filter.atTop (nhds ((2*c)*(4*straight c s+2*radius c s*δ*1))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul h₁))
  have h := le_of_tendsto_of_tendsto' hlim tendsto_const_nhds hb
  have hc := (sin_cos_pos (valid_angle_bounds ha).2.2).2
  have he : (2*c)*(4*straight c s+2*radius c s*δ*1)=candidateLength α := by
    change _*(4*straight c s+2*(s/(2*c))*δ*1)=8*c*straight c s+2*s*δ
    field_simp [show c ≠ 0 from hc.ne']
    ring
  exact he ▸ h

end CurvedProof.Curved
end

section
namespace CurvedProof.Curved
open Real Set

def reading (α θ : ℝ) (p q z : Point) : ℝ :=
  dot (rotate (-θ) (nPlus α)) p + dot (rotate (-θ) (nMinus α)) q +
    2*cos α*dot (rotate (-θ) nZero) z

def Seen (α : ℝ) (ha : ValidAngle α) (x : Point) : Prop :=
  (2*cos α) • x ∈ (path α ha).trace

theorem reading_coords (α θ : ℝ) (p q z : Point) :
    reading α θ p q z =
      sin (α+θ)*p.1+cos (α+θ)*p.2+sin (θ-α)*q.1+cos (θ-α)*q.2+
        2*cos α*(-sin θ*z.1-cos θ*z.2) := by
  simp [reading,dot,rotate,nPlus,nMinus,nZero,sin_add,cos_add,sin_sub,cos_sub]
  ring

theorem reading_bound {α : ℝ} (ha : ValidAngle α) (θ : ℝ) {p q z : Point}
    (hp : Seen α ha p) (hq : Seen α ha q) (hz : Seen α ha z) :
    (2*cos α)*reading α θ p q z ≤ gauge α (path α ha).trace θ := by
  have hc := (sin_cos_pos (valid_angle_bounds ha).2.2).2
  have each {u x : Point} (hx : Seen α ha x) :
      (2*cos α)*dot u x ≤ support (path α ha).trace u := by
    have h := (support_le_iff (path α ha).trace_nonempty (path α ha).trace_compact u _).mp le_rfl _ hx
    convert h using 1
    simp [dot]
    ring
  unfold reading gauge
  linarith only [each (u := rotate (-θ) (nPlus α)) hp,each (u := rotate (-θ) (nMinus α)) hq,
    mul_le_mul_of_nonneg_left (each (u := rotate (-θ) nZero) hz) (show 0 ≤ 2*cos α by positivity)]

theorem arm_seen {α : ℝ} (ha : ValidAngle α) {u : ℝ} (hu : u ∈ Icc 0 3) :
    Seen α ha (arm (cos α) (sin α) u) := by
  refine ⟨⟨u/6,by constructor <;> linarith [hu.1,hu.2]⟩,?_⟩
  exact walk_left ha hu.2

theorem mirror_seen {α : ℝ} (ha : ValidAngle α) {x : Point} (hx : Seen α ha x) :
    Seen α ha (mirror x) := by
  obtain ⟨t,ht⟩ := hx
  refine ⟨⟨1-(t:ℝ),⟨by linarith [t.2.2],by linarith [t.2.1]⟩⟩,?_⟩
  change walk _ _ (t:ℝ) = _ at ht
  change walk _ _ (1-(t:ℝ)) = _
  have he (c s v : ℝ) : walk c s (1-v) = mirror (walk c s v) := by
    rw [walk,walk,show 1-(1-v)=v by ring]
    ext <;> simp [mirror,T] <;> ring_nf; simp
  rw [he,ht]
  ext <;> simp [mirror]

theorem seen_vertices {α : ℝ} (ha : ValidAngle α) :
    Seen α ha P ∧ Seen α ha Q ∧ Seen α ha (T (cos α) (sin α)) := by
  have hp := arm_seen ha (u := 0) (by constructor <;> norm_num)
  rw [arm_start (le_refl 0)] at hp
  have ht := arm_seen ha (u := 3) (by constructor <;> norm_num)
  rw [arm_end ha (le_refl 3)] at ht
  have he : mirror P = Q := by ext <;> norm_num [mirror,P,Q]
  exact ⟨hp,he ▸ mirror_seen ha hp,ht⟩

theorem reading_mirror (α θ : ℝ) (p q z : Point) :
    reading α (-θ) (mirror q) (mirror p) (mirror z) = reading α θ p q z := by
  simp only [reading_coords,mirror,sin_add,cos_add,sin_sub,cos_sub,sin_neg,cos_neg]
  ring

theorem reading_between {α l r θ s : ℝ} (p q z : Point) (hθ : θ ∈ Icc l r)
    (width : r-l < π) (hs : 0 ≤ s) (hl : s ≤ reading α l p q z) (hr : s ≤ reading α r p q z) :
    s ≤ reading α θ p q z := by
  by_cases eh : l=r
  · have he : θ=l := by linarith [hθ.1,hθ.2]
    rwa [he]
  have hpos : 0 < sin (r-l) := sin_pos_of_pos_of_lt_pi (by
    have := hθ.1.trans hθ.2; exact sub_pos.mpr (lt_of_le_of_ne this eh)) width
  have hx := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ r-θ by linarith [hθ.2])
    (show r-θ ≤ π by linarith [hθ.1])
  have hy := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ-l by linarith [hθ.1])
    (show θ-l ≤ π by linarith [hθ.2])
  have add : sin (r-l) ≤ sin (r-θ)+sin (θ-l) := by
    conv_lhs => rw [show r-l=(r-θ)+(θ-l) by ring,sin_add]
    linarith only [mul_le_mul_of_nonneg_left (cos_le_one (θ-l)) hx,
      mul_le_mul_of_nonneg_right (cos_le_one (r-θ)) hy]
  have interp : sin (r-l)*reading α θ p q z =
      sin (r-θ)*reading α l p q z + sin (θ-l)*reading α r p q z := by
    simp only [reading_coords,sin_sub,sin_add,cos_add,cos_sub]
    ring
  apply (mul_le_mul_iff_right₀ hpos).mp
  linarith only [interp,mul_le_mul_of_nonneg_right add hs,
    mul_le_mul_of_nonneg_left hl hx,mul_le_mul_of_nonneg_left hr hy]

theorem tangent_direction (α : ℝ) : uT (cos α) (sin α) = direction (3*α-π) := by
  ext <;> simp [uT,tangentX,tangentY,direction,cos_sub,sin_sub,cos_three_mul,sin_three_mul]
  · ring
  · linear_combination -4*sin α*(sin_sq_add_cos_sq α)

private theorem J_direction (x : ℝ) : Jturn (direction x)=direction (x+π/2) := by
  ext <;> simp [Jturn,direction,cos_add,sin_add]

def normal (θ : ℝ) : Point := rotate (-θ) nZero

theorem normal_angle (θ : ℝ) : normal θ = direction (3*π/2-θ) := by
  rw [normal,show nZero = direction (π+π/2) by simp [nZero,direction,cos_add,sin_add], rotate_direction]
  congr 1
  ring

theorem circle_reading {α : ℝ} (ha : ValidAngle α) (θ : ℝ) :
    let c := cos α; let s := sin α
    reading α θ P (T c s) (center c s+radius c s • normal θ) = s := by
  dsimp only
  have hc := (sin_cos_pos (valid_angle_bounds ha).2.2).2.ne'
  simp [reading_coords,P,T,normal,rotate,nZero,center,radius,sin_add,cos_sub]
  field_simp [hc]
  linear_combination 8*sin α * (sin_sq_add_cos_sq θ)

def coreLeft (α : ℝ) := 2*π-3*α-arcAngle (cos α) (sin α)
def coreRight (α : ℝ) := 2*π-3*α

theorem normal_arc {α x : ℝ} :
    let c := cos α; let s := sin α; let δ := arcAngle c s
    rotate (-δ*x) (Jturn (uP c s)) = normal (coreLeft α+δ*x) := by
  dsimp only
  rw [uP,tangent_direction,rotate_direction,J_direction,rotate_direction,normal_angle]
  congr 1
  unfold coreLeft
  ring

theorem core_witness {α θ : ℝ} (ha : ValidAngle α) (h : θ ∈ Icc (coreLeft α) (coreRight α)) :
    let c := cos α; let s := sin α
    ∃ z, Seen α ha z ∧ reading α θ P (T c s) z=s := by
  dsimp only
  let δ := arcAngle (cos α) (sin α)
  have hd : 0 ≤ δ := (positive_parameters ha).2.2.1
  have width : coreRight α=coreLeft α+δ := by dsimp [coreLeft,coreRight,δ]; ring
  obtain ⟨x,hx,he⟩ : ∃ x ∈ Icc (0:ℝ) 1, coreLeft α+δ*x=θ := by
    by_cases hd₀ : δ=0
    · exact ⟨0,⟨le_rfl,by norm_num⟩,by linarith [h.1,h.2]⟩
    · have hd' := lt_of_le_of_ne hd (Ne.symm hd₀)
      refine ⟨(θ-coreLeft α)/δ,⟨div_nonneg (by linarith [h.1]) hd, (div_le_one hd').mpr (by linarith [h.2])⟩,?_⟩
      field_simp
      ring
  have hv := arm_seen ha (u := 1+x) (by constructor <;> linarith [hx.1,hx.2])
  rw [arm_middle ha hx,normal_arc] at hv
  change coreLeft α + arcAngle (cos α) (sin α)*x=θ at he
  rw [he] at hv
  exact ⟨_,hv,circle_reading ha θ⟩

theorem core_end_tests {α : ℝ} (ha : ValidAngle α) :
    let c := cos α; let s := sin α
    reading α (coreLeft α) P (T c s) P=s ∧ reading α (coreRight α) P (T c s) (T c s)=s := by
  dsimp only
  let c := cos α
  let s := sin α
  let l := straight c s
  obtain ⟨_,_,hP,hT⟩ := tangent_junctions ha
  change P+l • uP c s = center c s+radius c s • Jturn (uP c s) at hP
  change T c s-l • uT c s = center c s+radius c s • Jturn (uT c s) at hT
  have he₁ : normal (coreLeft α) = Jturn (uP c s) := by
    simpa [rotate] using (@normal_arc α 0).symm
  have he₂ : normal (coreRight α) = Jturn (uT c s) := by
    change _ = Jturn (uT (cos α) (sin α))
    rw [normal_angle,tangent_direction,J_direction]
    congr 1; unfold coreRight; ring
  have dp (u : Point) : dot (Jturn u) u=0 := by simp [dot,Jturn]; ring
  have ds (n x : Point) (a : ℝ) : dot n (a • x)=a*dot n x := by simp [dot]; ring
  have dd (n x y : Point) : dot n (x-y)=dot n x-dot n y := by simp [dot]; ring
  constructor
  · have hh := circle_reading ha (coreLeft α)
    change reading α _ P (T c s) (center c s+radius c s • normal (coreLeft α))=s at hh
    rw [he₁,← hP] at hh
    unfold reading at *
    change _ + _ + _*dot (normal (coreLeft α)) (P+l • uP c s)=s at hh
    rw [dot_add,ds,he₁,dp,mul_zero,add_zero,← he₁] at hh
    exact hh
  · have hh := circle_reading ha (coreRight α)
    change reading α _ P (T c s) (center c s+radius c s • normal (coreRight α))=s at hh
    rw [he₂,← hT] at hh
    unfold reading at *
    change _ + _ + _*dot (normal (coreRight α)) (T c s-l • uT c s)=s at hh
    rw [dd,ds,he₂,dp,mul_zero,sub_zero,← he₂] at hh
    exact hh
end CurvedProof.Curved
end

section
namespace CurvedProof.Curved
open Real Set CurvedProof.Algebra

private theorem read_vertices (α θ : ℝ) :
    let c := cos α; let s := sin α; let t := T c s; let h := height c s
    reading α θ Q P P = sin (α+θ) ∧
    reading α θ Q t P = sin (α+θ)+(sin (θ-α)/2+h*cos (θ-α)) ∧
    reading α θ P t P = sin (θ-α)/2+h*cos (θ-α) ∧
    reading α θ P t t = -sin (α+θ)/2-h*cos (α+θ) ∧
    reading α θ P Q t = -(s+2*c*h)*cos θ := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals simp only [reading_coords,P,Q,T,sin_add,sin_sub,cos_add,cos_sub]; ring

theorem switch_bound {α : ℝ} (ha : ValidAngle α) :
    let c := cos α; let s := sin α; let h := height c s; let β := arctan (2*h)
    s ≤ -(s+2*c*h)*cos (α+β) := by
  dsimp only
  let c := cos α
  let s := sin α
  let h := height c s
  have ⟨_,_,hl,hu⟩ := interval_cosine ha
  change 0.173 < c at hl
  change c < 0.195 at hu
  obtain ⟨hsl,hv,_,_,_,_,_,hf⟩ := coarse_parameters ha
  change 0.98 < s at hsl
  change 0 < V c at hv
  change F c ≤ 0 at hf
  have unit : s^2=1-c^2 := by dsimp [c,s]; linarith [sin_sq_add_cos_sq α]
  have hsp : 0 < s := by linarith
  have hcp : 0 < c := by linarith
  have hs1 : s ≤ 1 := sin_le_one _
  have hv₁ : V c ≤ 1 := by unfold V; nlinarith [sq_nonneg c]
  have hbig : 0.78 < h := by
    apply (lt_div_iff₀ hv).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hv₁ (by norm_num : (0:ℝ) ≤ 0.78),
      mul_lt_mul_of_pos_left (show 0.805 < 1-c by linarith) hsp,hsl]
  have hhpos : 0 < h := by linarith
  have hn : 0 < (s+2*c*h)*(2*h*s-c) := by
    apply mul_pos (by positivity)
    nlinarith only [mul_lt_mul_of_pos_right hbig hsp,hsl,hu]
  let poly := 16*c^5-8*c^4-16*c^3+8*c^2+3*c-1
  have hp : poly ≤ 0 := by dsimp [poly]; dyadic_interval +kernel [prec := 18]
  have prod : 0 ≤ (1-c)^2*(c+1)*(1-2*c)*(F c*poly) := by
    have h1 : 0 ≤ 1-2*c := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) h1)
      (mul_nonneg_of_nonpos_of_nonpos hf hp)
  have id : (((s+2*c*h)*(2*h*s-c))^2-s^2*(1+(2*h)^2))*(V c)^4 =
      (1-c)^2*(c+1)*(1-2*c)*(F c*poly) := by
    dsimp [h,height,poly]
    field_simp [hv.ne']
    dsimp [V,F]
    grobner
  have sq : s^2*(1+(2*h)^2) ≤ ((s+2*c*h)*(2*h*s-c))^2 := by
    have := nonneg_of_mul_nonneg_left (id ▸ prod) (pow_pos hv 4)
    linarith
  let R := sqrt (1+(2*h)^2)
  have hR : 0 < R := sqrt_pos.mpr (by positivity)
  have hR' : R^2=1+(2*h)^2 := sq_sqrt (by positivity)
  have he : s*R ≤ (s+2*c*h)*(2*h*s-c) := by
    apply le_of_sq_le_sq _ hn.le
    rwa [mul_pow,hR']
  change s ≤ -(s+2*c*h)*cos (α+arctan (2*h))
  rw [cos_add,cos_arctan,sin_arctan]
  change s ≤ -(s+2*c*h)*(c*(1/R)-s*(2*h/R))
  refine ((le_div_iff₀ hR).mpr he).trans (le_of_eq ?_)
  field_simp [hR.ne']
  ring

private theorem vertex_end_tests {α : ℝ} (ha : ValidAngle α) :
    let c := cos α; let s := sin α; let t := T c s; let β := arctan (2*height c s)
    s ≤ reading α 0 Q P P ∧ s ≤ reading α (π-2*α) Q P P ∧
    s ≤ reading α (π-2*α) Q t P ∧ s ≤ reading α (π-α) Q t P ∧
    s ≤ reading α (π-α) P t P ∧
    s ≤ reading α (α+β) P t t ∧ s ≤ reading α (α+β) P Q t ∧
    s ≤ reading α π P Q t := by
  dsimp only
  let c := cos α
  let s := sin α
  let h := height c s
  let β := arctan (2*h)
  have hp := (valid_angle_bounds ha).2.2
  obtain ⟨hs,hc⟩ := sin_cos_pos hp
  obtain ⟨_,hv,hH,_,_,_,_,hf⟩ := coarse_parameters ha
  change 0 < V c at hv
  change F c ≤ 0 at hf
  change 0 < s at hs
  change 0 < c at hc
  have hh : 0 ≤ h := div_nonneg (mul_nonneg hs.le (by dsimp [c]; linarith [(interval_cosine ha).2.2.2])) hv.le
  have tn := tangent_numerator c s
  have nn : 0 ≤ h*tangentX c-tangentY c s/2 := by
    have hh₁ : (2*h*tangentX c-tangentY c s)*V c = -s*F c := by
      calc
        _ = 2*s*(1-c)*tangentX c - tangentY c s*V c := by
          dsimp [h,height]; field_simp [hv.ne']
        _ = _ := tn
    have hb : 0 ≤ -s*F c := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hs.le) hf
    nlinarith only [nonneg_of_mul_nonneg_left (hh₁ ▸ hb) hv]
  have ht := tangent_direction α
  have c3 := congrArg Prod.fst ht
  have s3 := congrArg Prod.snd ht
  change tangentX c=cos (3*α-π) at c3
  change tangentY c s=sin (3*α-π) at s3
  have corner : sin (π-2*α)/2+h*cos (π-2*α)=s := by
    rw [sin_pi_sub,cos_pi_sub,sin_two_mul,cos_two_mul]
    change 2*s*c/2+h* -(2*c^2-1)=s
    dsimp [h,height]; field_simp [hv.ne']; unfold V; ring
  have switch := switch_bound ha
  have bot (θ : ℝ) : reading α θ P Q (T c s) = -(s+2*c*h)*cos θ := (read_vertices α θ).2.2.2.2
  have eqswitch : reading α (α+β) P (T c s) (T c s) = reading α (α+β) P Q (T c s) := by
    simp only [reading_coords,P,Q,T,show α+β-α=β by ring]
    dsimp [β]
    rw [sin_arctan,cos_arctan]
    dsimp only [h,c,s]; ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [(read_vertices _ _).1,add_zero]
  · rw [(read_vertices _ _).1,show α+(π-2*α)=π-α by ring,sin_pi_sub]
  · rw [(read_vertices _ _).2.1,show α+(π-2*α)=π-α by ring,sin_pi_sub,
      show π-2*α-α= -(3*α-π) by ring,sin_neg,cos_neg,← c3,← s3]
    change s ≤ s+(-tangentY c s/2+h*tangentX c)
    linarith
  · rw [(read_vertices _ _).2.1,show α+(π-α)=π by ring,sin_pi,
      show π-α-α=π-2*α by ring,zero_add,corner]
  · rw [(read_vertices _ _).2.2.1,show π-α-α=π-2*α by ring,corner]
  · rw [eqswitch,bot]; exact switch
  · rw [bot]; exact switch
  · rw [bot,cos_pi]; nlinarith only [mul_nonneg hc.le hh]

def Witness (α : ℝ) (ha : ValidAngle α) (θ : ℝ) :=
  ∃ p q z, Seen α ha p ∧ Seen α ha q ∧ Seen α ha z ∧ sin α ≤ reading α θ p q z

private theorem half_turn_witness {α : ℝ} (ha : ValidAngle α) {θ : ℝ} (ht : θ ∈ Icc 0 π) :
    Witness α ha θ := by
  let t := T (cos α) (sin α)
  let β := arctan (2*height (cos α) (sin α))
  obtain ⟨hp,hq,hT⟩ := seen_vertices ha
  obtain ⟨a,b,c,d,e,f,g,k⟩ := vertex_end_tests ha
  obtain ⟨hL,hR⟩ := core_end_tests ha
  obtain ⟨lo,hi,hα,hα'⟩ := valid_angle_bounds ha
  change α ≤ 4*π/9 at hi
  have hδ := (positive_parameters ha).2.2.2
  have hδ' := (positive_parameters ha).2.2.1
  have hs := (sin_cos_pos ⟨hα,hα'⟩).1.le
  have hb : β < π/2 := arctan_lt_pi_div_two _
  have heightpos : 0 ≤ height (cos α) (sin α) := div_nonneg
    (mul_nonneg hs (sub_nonneg.mpr (cos_le_one _))) (coarse_parameters ha).2.1.le
  have hb' : 0 ≤ β := arctan_nonneg.mpr (by positivity)
  by_cases h₁ : θ ≤ π-2*α
  · exact ⟨Q,P,P,hq,hp,hp,reading_between _ _ _ ⟨ht.1,h₁⟩ (by linarith) hs a b⟩
  by_cases h₂ : θ ≤ π-α
  · exact ⟨Q,t,P,hq,hT,hp,reading_between _ _ _ ⟨le_of_not_ge h₁,h₂⟩ (by linarith [pi_pos]) hs c d⟩
  by_cases h₃ : θ ≤ coreLeft α
  · exact ⟨P,t,P,hp,hT,hp,reading_between _ _ _ ⟨le_of_not_ge h₂,h₃⟩
      (by unfold coreLeft; linarith) hs e hL.ge⟩
  by_cases h₄ : θ ≤ coreRight α
  · obtain ⟨z,hz,hr⟩ := core_witness ha ⟨le_of_not_ge h₃,h₄⟩
    exact ⟨P,t,z,hp,hT,hz,hr.ge⟩
  by_cases h₅ : θ ≤ α+β
  · exact ⟨P,t,t,hp,hT,hT,reading_between _ _ _ ⟨le_of_not_ge h₄,h₅⟩
      (by unfold coreRight; linarith [pi_pos]) hs hR.ge f⟩
  · exact ⟨P,Q,t,hp,hq,hT,reading_between _ _ _ ⟨le_of_not_ge h₅,ht.2⟩ (by linarith) hs g k⟩

theorem all_angles_witness {α : ℝ} (ha : ValidAngle α) (θ : ℝ) : Witness α ha θ := by
  obtain ⟨φ,hφ,hrot⟩ := rotation_one_turn θ
  have hs : sin φ=sin θ := by simpa [rotate] using congrArg Prod.snd (hrot (1,0))
  have hc : cos φ=cos θ := by simpa [rotate] using congrArg Prod.fst (hrot (1,0))
  have same (p q z : Point) : reading α φ p q z = reading α θ p q z := by
    simp only [reading_coords,sin_add,cos_add,sin_sub,cos_sub,hs,hc]
  suffices H : Witness α ha φ by
    obtain ⟨p,q,z,hp,hq,hz,he⟩ := H
    exact ⟨p,q,z,hp,hq,hz,same _ _ _ ▸ he⟩
  by_cases low : φ ≤ π
  · exact half_turn_witness ha ⟨hφ.1,low⟩
  obtain ⟨p,q,z,hp,hq,hz,he⟩ := half_turn_witness ha (θ := 2*π-φ) ⟨by linarith [hφ.2],by linarith⟩
  refine ⟨mirror q,mirror p,mirror z,mirror_seen ha hq,mirror_seen ha hp,mirror_seen ha hz,?_⟩
  have hangle (x y v : Point) : reading α φ x y v = reading α (-(2*π-φ)) x y v := by
    simp only [reading,dot,rotate,neg_neg,sin_neg,cos_neg,
      show 2*π-φ= -φ+2*π by ring,sin_add_two_pi,cos_add_two_pi]
  rw [hangle,reading_mirror]
  exact he

theorem candidate_escapes {α : ℝ} (ha : ValidAngle α) : Escapes α (path α ha) := by
  intro θ t fit
  have small := (interior_fit_iff (valid_angle_bounds ha).2.2 (path α ha).trace_nonempty
    (path α ha).trace_compact θ).mp ⟨t,fit⟩
  obtain ⟨p,q,z,hp,hq,hz,he⟩ := all_angles_witness ha θ
  have hc := (sin_cos_pos (valid_angle_bounds ha).2.2).2
  linarith only [small,reading_bound ha θ hp hq hz,mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2*cos α by positivity)]

theorem upper_bound {α : ℝ} (ha : ValidAngle α) : escapeLength α ≤ candidateLength α := by
  apply csInf_le
  · exact ⟨0,fun _ ⟨γ,_,h⟩ => h ▸ γ.length_nonneg⟩
  · exact ⟨path α ha,candidate_escapes ha,path_length ha⟩

end CurvedProof.Curved
end

section
namespace CurvedProof.Curved
open Set Real

private def wedge (α : ℝ) (x : Point) : Prop :=
  0 ≤ x.1 ∧ 0 ≤ x.2 ∧ cos α*x.2 ≤ sin α*x.1

private theorem wedge_ray {α β : ℝ} (hα : 0 ≤ α ∧ α ≤ π/2) (hβ : β ∈ Icc 0 α) :
    wedge α (direction β) := by
  have hc := cos_nonneg_of_mem_Icc (show β ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [hβ.1,pi_pos],hβ.2.trans hα.2⟩)
  have hs := sin_nonneg_of_nonneg_of_le_pi hβ.1 (by linarith [hβ.2,hα.2,pi_pos])
  have hd := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ α-β by linarith [hβ.2]) (by linarith [hα.2,hβ.1,pi_pos])
  rw [sin_sub] at hd
  exact ⟨hc,hs,by dsimp [direction]; linarith only [hd]⟩

private theorem wedge_add {α : ℝ} {x y : Point} (hx : wedge α x) (hy : wedge α y) : wedge α (x+y) :=
  ⟨add_nonneg hx.1 hy.1,add_nonneg hx.2.1 hy.2.1,by
    change cos α*(x.2+y.2) ≤ sin α*(x.1+y.1)
    linarith only [hx.2.2,hy.2.2]⟩

private theorem wedge_smul {α k : ℝ} {x : Point} (hk : 0 ≤ k) (hx : wedge α x) : wedge α (k • x) :=
  ⟨mul_nonneg hk hx.1,mul_nonneg hk hx.2.1,by
    change cos α*(k*x.2) ≤ sin α*(k*x.1)
    linarith only [mul_le_mul_of_nonneg_left hx.2.2 hk]⟩

private theorem arc_displacement (γ δ x y : ℝ) :
    direction (γ+π/2-δ*y)-direction (γ+π/2-δ*x) =
      (2*sin (δ*(y-x)/2)) • direction (γ-δ*(y+x)/2) := by
  let m := γ-δ*(y+x)/2
  let e := δ*(y-x)/2
  change _=(2*sin e) • direction m
  rw [show γ+π/2-δ*y=(m+π/2)-e by dsimp [m,e]; ring,
    show γ+π/2-δ*x=(m+π/2)+e by dsimp [m,e]; ring]
  ext <;> simp [direction,cos_add,sin_add,cos_sub,sin_sub] <;> ring

private theorem arm_wedge {α : ℝ} (ha : ValidAngle α) {u v : ℝ} (huv : u ≤ v) :
    wedge α (arm (cos α) (sin α) v-arm (cos α) (sin α) u) := by
  let c := cos α
  let s := sin α
  let δ := arcAngle c s
  let γ := 3*α-π+δ
  let n := Jturn (uP c s)
  obtain ⟨lo,hi,hα,hα'⟩ := valid_angle_bounds ha
  change α ≤ 4*π/9 at hi
  obtain ⟨hl,_,hd,hd'⟩ := positive_parameters ha
  change 0 ≤ δ at hd
  change δ < 0.128 at hd'
  have hT : 0 ≤ 3*α-π := by linarith [pi_pos]
  have hP : γ ≤ α := by dsimp [γ]; linarith [pi_gt_three]
  have hr (z : ℝ) (hz : z ∈ Icc 0 α) := wedge_ray ⟨hα.le,hα'.le⟩ hz
  have h₁ : uP c s=direction γ := by
    change rotate δ (uT (cos α) (sin α))=direction γ
    rw [tangent_direction,rotate_direction]
  have hn : n=direction (γ+π/2) := by
    dsimp only [n]; rw [h₁]; ext <;> simp [Jturn,direction,cos_add,sin_add]
  let x := clip (u-1)
  let y := clip (v-1)
  have hx : 0 ≤ x := clip_nonneg _
  have hy : y ≤ 1 := clip_le_one _
  have hxy : x ≤ y := clip_mono (by linarith)
  have hmid : γ-δ*(y+x)/2 ∈ Icc 0 α := by
    have hv : δ*(y+x) ≤ δ*2 := mul_le_mul_of_nonneg_left (by linarith) hd
    have hu : 0 ≤ δ*(y+x) := mul_nonneg hd (by linarith)
    dsimp only [γ] at *
    constructor <;> linarith
  have hangle : 0 ≤ δ*(y-x)/2 ∧ δ*(y-x)/2 ≤ π := by
    have hpos := mul_nonneg hd (sub_nonneg.mpr hxy)
    have hsml := mul_le_mul_of_nonneg_left (show y-x ≤ 1 by linarith) hd
    constructor <;> linarith [pi_gt_three]
  have flip (t : ℝ) : rotate (-δ*t) n=direction (γ+π/2-δ*t) := by
    rw [hn,rotate_direction]; congr 1; ring
  have harc : wedge α (rotate (-δ*y) n-rotate (-δ*x) n) := by
    rw [flip,flip,arc_displacement]
    exact wedge_smul (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi hangle.1 hangle.2)) (hr _ hmid)
  have sc := sin_cos_pos ⟨hα,hα'⟩
  have rad : 0 ≤ radius c s := div_nonneg sc.1.le (mul_nonneg (by norm_num) sc.2.le)
  let l := straight c s
  have he : arm c s v-arm c s u =
      (l*(clip v-clip u)) • uP c s + radius c s • (rotate (-δ*y) n-rotate (-δ*x) n) +
        (l*(clip (v-2)-clip (u-2))) • uT c s := by
    dsimp only [arm,n,x,y,l,δ]
    simp only [mul_sub,sub_smul,smul_sub]
    abel
  change wedge α (arm c s v-arm c s u)
  rw [he]
  apply wedge_add (wedge_add (wedge_smul (mul_nonneg hl.le (sub_nonneg.mpr (clip_mono huv))) ?_)
    (wedge_smul rad harc)) (wedge_smul (mul_nonneg hl.le (sub_nonneg.mpr (clip_mono (by linarith)))) ?_)
  · rw [h₁]; exact hr _ ⟨by dsimp [γ]; linarith,hP⟩
  · change wedge α (uT (cos α) (sin α))
    rw [tangent_direction]
    exact hr _ ⟨hT,by dsimp [γ] at hP; linarith⟩

theorem arm_left_of_axis {α u : ℝ} (ha : ValidAngle α) (hu : u ≤ 3) :
    (arm (cos α) (sin α) u).1 ≤ 0 := by
  have h := (arm_wedge ha hu).1
  rw [arm_end ha (le_refl 3)] at h
  simpa [T] using h

theorem candidate_fits_closed {α : ℝ} (ha : ValidAngle α) :
    FitsClosed α 0 0 (path α ha).trace := by
  let c := cos α
  let s := sin α
  have ⟨hs,hc⟩ := sin_cos_pos (valid_angle_bounds ha).2.2
  change 0 < c at hc
  change 0 < s at hs
  have left {u : ℝ} (hu : u ∈ Icc 0 3) :
      let a := arm c s u
      0 ≤ a.2 ∧ s*a.1+c*a.2 ≤ s/2 ∧ -s*a.1+c*a.2 ≤ s/2 := by
    have h1 := arm_wedge ha (u := 0) hu.1
    rw [arm_start (le_refl 0)] at h1
    have h2 := arm_wedge ha (v := 3) hu.2
    rw [arm_end ha (le_refl 3)] at h2
    let a := arm c s u
    change 0 ≤ a.1-(-1/2) ∧ 0 ≤ a.2-0 ∧ c*(a.2-0) ≤ s*(a.1-(-1/2)) at h1
    have ord : a.1 ≤ 0 := by simpa [T] using h2.1
    change 0 ≤ a.2 ∧ _ ∧ _
    exact ⟨by linarith [h1.2.1],by linarith only [h1.2.2,mul_nonpos_of_nonneg_of_nonpos hs.le ord],
      by linarith only [h1.2.2]⟩
  have unit {a : Point} (ha' : 0 ≤ a.2 ∧ s*a.1+c*a.2 ≤ s/2 ∧ -s*a.1+c*a.2 ≤ s/2) :
      (2*c) • a ∈ forest α := by
    rw [mem_forest_iff (valid_angle_bounds ha).2.2]
    change 0*(2*c*a.1)+(-1)*(2*c*a.2) ≤ 0 ∧ s*(2*c*a.1)+c*(2*c*a.2) ≤ s*c ∧
      -s*(2*c*a.1)+c*(2*c*a.2) ≤ s*c
    have hval : 0 ≤ 2*c := by positivity
    exact ⟨by nlinarith only [mul_nonneg hval ha'.1],by nlinarith only [mul_le_mul_of_nonneg_left ha'.2.1 hval],
      by nlinarith only [mul_le_mul_of_nonneg_left ha'.2.2 hval]⟩
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  rw [show ∀ x : Point, placement 0 0 x = x by intro x; simp [placement,rotate]]
  change walk c s (t:ℝ) ∈ forest α
  by_cases h : (t:ℝ) ≤ 1/2
  · have u : 6*(t:ℝ) ∈ Icc (0:ℝ) 3 := ⟨by linarith [t.2.1],by linarith⟩
    rw [show (t:ℝ)=(6*(t:ℝ))/6 by ring,walk_left ha u.2]
    exact unit (left u)
  · let u := 6*(1-(t:ℝ))
    have hu : u ∈ Icc (0:ℝ) 3 := by dsimp [u]; constructor <;> linarith [t.2.2]
    rw [show (t:ℝ)=(6-u)/6 by dsimp [u]; ring,walk_right ha hu.2]
    obtain ⟨h₀,h₁,h₂⟩ := left hu
    exact unit ⟨h₀,by dsimp [mirror]; linarith only [h₂],by dsimp [mirror]; linarith only [h₁]⟩

theorem candidate_minimum {α : ℝ} (ha : ValidAngle α) :
    IsLeast (Set.range (gauge α (path α ha).trace)) (2*sin α*cos α) := by
  have hc := (sin_cos_pos (valid_angle_bounds ha).2.2).2
  have low (θ : ℝ) : 2*sin α*cos α ≤ gauge α (path α ha).trace θ := by
    obtain ⟨_,_,_,hp,hq,hz,he⟩ := all_angles_witness ha θ
    linarith only [reading_bound ha θ hp hq hz,
      mul_le_mul_of_nonneg_left he (show 0 ≤ 2*cos α by positivity)]
  have hi := (closed_fit_iff (valid_angle_bounds ha).2.2 (path α ha).trace_nonempty
    (path α ha).trace_compact 0).mp ⟨0,candidate_fits_closed ha⟩
  exact ⟨⟨0,le_antisymm hi (low 0)⟩,fun _ ⟨θ,he⟩ => he ▸ low θ⟩
end CurvedProof.Curved
end

section
namespace CurvedProof
open Set Real

theorem hull_in_segment_iff (p : Polygon) :
    p.collinear ↔ ∃ a b : Point, convexHull ℝ p.vertices ⊆ segment ℝ a b := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a,b,convexHull_min ?_ (convex_segment ..)⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨t,h₀,h₁,ht⟩ := h i
    rw [segment_eq_image]
    exact ⟨t,⟨h₀,h₁⟩,ht.symm⟩
  · rintro ⟨a,b,h⟩
    refine ⟨a,b,?_⟩
    intro i
    have hv := h (subset_convexHull ℝ _ (show p.vertex i ∈ p.vertices from ⟨i,rfl⟩))
    rw [segment_eq_image] at hv
    obtain ⟨t,⟨h₀,h₁⟩,he⟩ := hv
    exact ⟨t,h₀,h₁,he.symm⟩

theorem gauge_of_same_hull (p q : Polygon) (he : convexHull ℝ p.vertices=convexHull ℝ q.vertices)
    (α θ : ℝ) : gauge α p.vertices θ=gauge α q.vertices θ := by
  have upper (a b : Polygon) (hh : a.vertices ⊆ convexHull ℝ b.vertices) (u : Point) :
      support a.vertices u ≤ support b.vertices u := by
    have ha : a.vertices.Nonempty := ⟨_,⟨0,rfl⟩⟩
    have hb : b.vertices.Nonempty := ⟨_,⟨0,rfl⟩⟩
    have B : b.vertices ⊆ {x | dot u x ≤ support b.vertices u} :=
      (support_le_iff hb (finite_range _).isCompact u _).mp le_rfl
    apply (support_le_iff ha (finite_range _).isCompact _ _).mpr
    exact hh.trans (convexHull_min B (convex_halfSpace_le (projection u).toLinearMap.isLinear _))
  have eq (u : Point) : support p.vertices u=support q.vertices u :=
    le_antisymm (upper p q (he ▸ subset_convexHull ℝ p.vertices) u)
      (upper q p (he.symm ▸ subset_convexHull ℝ q.vertices) u)
  simp only [gauge,eq]

def ShortestSweepAt (α : ℝ) : Prop :=
  ∀ p : Polygon, ¬ p.collinear → IsShortestVertexVisit p →
    ∃ q : Polygon, ∃ phase : ℝ, q.length ≤ p.length ∧
      (∀ θ, gauge α p.vertices (θ+phase) = gauge α q.vertices θ) ∧ Nonempty (SweepFrame α q)

theorem sweep_of_shortest {α : ℝ} (sweep : ShortestSweepAt α) : NormalSweepAt α := by
  intro p hp
  obtain ⟨q,hq,hlen,_,hh⟩ := shortest_extreme_visit p
  have hnq : ¬q.collinear := by
    rw [hull_in_segment_iff,hh,← hull_in_segment_iff]
    exact hp
  obtain ⟨r,φ,hr,hg,hf⟩ := sweep q hnq hq
  exact ⟨r,φ,hr.trans hlen,fun θ => (gauge_of_same_hull p q hh.symm _ _).trans (hg θ),hf⟩

theorem eighty_from_shortest_sweep (sweep : ShortestSweepAt alpha80) :
    IsLeast (escapeSpectrum alpha80) (4*cos alpha80) ∧ escapeLength alpha80=4*cos alpha80 :=
  (eighty_of_sweep (sweep_of_shortest sweep)).2

namespace Curved

theorem exact_from_sweep_and_ordinary {α : ℝ} (ha : ValidAngle α)
    (sweep : ShortestSweepAt α) (ordinary : OrdinaryOrderAt α) :
    Escapes α (path α ha) ∧ (path α ha).length=candidateLength α ∧
    IsLeast (escapeSpectrum α) (candidateLength α) ∧ escapeLength α=candidateLength α := by
  have le := least_escape_from_upper_and_lower α (candidateLength α) (path α ha) (path_length ha)
    (candidate_escapes ha) (curved_lower_of_sweep_and_ordinary ha (sweep_of_shortest sweep) ordinary)
  exact ⟨candidate_escapes ha,path_length ha,le,escapeLength_eq_of_isLeast le⟩

end Curved
end CurvedProof
end

section
namespace CurvedProof
open Real Set

theorem support_two_pi (p : Polygon) (i : Fin (p.n+1)) (x : ℝ) :
    SupportsAt p i (x+2*π) ↔ SupportsAt p i x := by
  simp only [SupportsAt,direction,cos_add_two_pi,sin_add_two_pi]

private theorem support_reverse {p : Polygon} {i : Fin (p.n+1)} {θ : ℝ} (h : SupportsAt p i θ) :
    SupportsAt (reversed p) i.rev θ := by
  intro j
  change dot (direction θ) (p.vertex j.rev) ≤ dot (direction θ) (p.vertex i.rev.rev)
  rw [Fin.rev_rev]
  exact h j.rev

private def turn_over {p : Polygon} (F : OrientedSweep p) (sg : F.sign=1) : OrientedSweep (reversed p) where
  top := F.top.rev
  base := F.base
  sign := -1
  unit_sign := Or.inr rfl
  earlier := F.later.rev
  later := F.earlier.rev
  early_time := Fin.rev_lt_rev.mpr F.late_time
  late_time := Fin.rev_lt_rev.mpr F.early_time
  early_base := support_reverse F.late_base
  late_base := support_reverse F.early_base
  tangent_order := by
    have h := F.tangent_order
    rw [sg,one_mul,dot_sub] at h
    change 0≤ -1*dot _ (p.vertex F.later.rev.rev-p.vertex F.earlier.rev.rev)
    rw [Fin.rev_rev,Fin.rev_rev,dot_sub]
    linarith only [h]
  highest := by
    have h := F.highest
    rw [sg,one_mul] at h
    apply support_reverse
    apply (support_two_pi p _ _).mp
    rwa [show F.base+ -1*π+2*π=F.base+π by ring]
  early_half := by
    intro x hx
    obtain ⟨j,hj,hs⟩ := F.late_half x hx
    exact ⟨j.rev,Fin.rev_le_rev.mpr hj,support_reverse (by simpa [sg,sub_eq_add_neg] using hs)⟩
  late_half := by
    intro x hx
    obtain ⟨j,hj,hs⟩ := F.early_half x hx
    exact ⟨j.rev,Fin.rev_le_rev.mpr hj,support_reverse (by simpa [sg] using hs)⟩

private theorem horizontal_frame {α : ℝ} (hα : 0≤α ∧ α≤π/2)
    (p : Polygon) (he : IsShortestVertexVisit p) (F : OrientedSweep p) (sg : F.sign= -1) :
    ∃ q : Polygon, ∃ phase : ℝ, q.length ≤ p.length ∧
      (∀ θ, gauge α p.vertices (θ+phase)=gauge α q.vertices θ) ∧ Nonempty (SweepFrame α q) := by
  let b := F.base
  let ρ := -(π/2)-b
  let t := -rotate ρ (p.vertex F.earlier)
  let q := moved p ρ t
  let n := direction b
  let v := perpendicular n
  let d := dot v (p.vertex F.later-p.vertex F.earlier)
  have coord (i : Fin (p.n+1)) : q.vertex i =
      (dot v (p.vertex i-p.vertex F.earlier),-dot n (p.vertex i-p.vertex F.earlier)) := by
    ext <;> simp [q,moved,placement,t,ρ,v,n,b,dot,perpendicular,direction,rotate,cos_sub,sin_sub] <;> ring
  have above (i : Fin (p.n+1)) : 0≤(q.vertex i).2 := by
    rw [coord]
    change 0≤ -dot n (p.vertex i-p.vertex F.earlier)
    rw [dot_sub]
    exact neg_nonneg.mpr (sub_nonpos.mpr (F.early_base i))
  have tie : dot n (p.vertex F.later)=dot n (p.vertex F.earlier) := le_antisymm (F.early_base _) (F.late_base _)
  have ly : dot n (p.vertex F.later-p.vertex F.earlier)=0 := by rw [dot_sub,tie,sub_self]
  have P0 : q.vertex F.earlier=(0,0) := by rw [coord,sub_self]; simp [dot]
  have Q0 : q.vertex F.later=(d,0) := by rw [coord,ly,neg_zero]
  have hd : 0<d := by
    have h := F.tangent_order
    rw [sg,neg_one_mul,dot_sub] at h
    have nonneg : 0≤d := by dsimp [d]; rw [dot_sub]; linarith only [h]
    apply lt_of_le_of_ne nonneg
    intro zero
    have eq : q.vertex F.earlier=q.vertex F.later := by rw [P0,Q0,zero]
    exact (F.early_time.trans F.late_time).ne ((moved_shortest he ρ t).1 eq)
  have transport (i : Fin (p.n+1)) (φ : ℝ) (h : SupportsAt p i (φ-ρ)) : SupportsAt q i φ := by
    intro j
    have read (k : Fin (p.n+1)) : dot (direction φ) (q.vertex k)=dot (direction (φ-ρ)) (p.vertex k)+dot (direction φ) t := by
      change dot _ (rotate ρ _+t)=_
      rw [dot_add,dot_rotate,rotate_direction,sub_eq_add_neg]
    change Fin (p.n+1) at j
    rw [read j,read i]; linarith only [h j]
  have left (φ : ℝ) (hφ : φ∈Icc (π/2) (3*π/2)) :
      ∃ i : Fin (p.n+1), i≤F.top ∧ SupportsAt q i φ := by
    obtain ⟨i,hi,hs⟩ := F.early_half (3*π/2-φ) ⟨by linarith [hφ.2],by linarith [hφ.1]⟩
    rw [sg,neg_one_mul] at hs
    refine ⟨i,hi,transport i φ ?_⟩
    rw [show φ-ρ=(F.base+ -(3*π/2-φ))+2*π by dsimp [ρ,b]; ring,support_two_pi]
    exact hs
  have right (φ : ℝ) (hφ : φ∈Icc (-(π/2)) (π/2)) :
      ∃ i : Fin (p.n+1), F.top ≤ i ∧ SupportsAt q i φ := by
    obtain ⟨i,hi,hs⟩ := F.late_half (φ+π/2) ⟨by linarith [hφ.1],by linarith [hφ.2]⟩
    rw [sg,neg_one_mul,sub_neg_eq_add] at hs
    exact ⟨i,hi,transport i φ (by rwa [show φ-ρ=F.base+(φ+π/2) by dsimp [ρ,b]; ring])⟩
  have high : SupportsAt q F.top (π/2) := by
    apply transport
    rw [show π/2-ρ=(F.base+F.sign*π)+2*π by dsimp [ρ,b]; rw [sg]; ring,support_two_pi]
    exact F.highest
  obtain ⟨A,hA,sA⟩ := left (π/2+α) ⟨by linarith [hα.1],by linarith [hα.2,pi_pos]⟩
  obtain ⟨B,hB,sB⟩ := left (3*π/2-2*α) ⟨by linarith [hα.2],by linarith [hα.1]⟩
  obtain ⟨C,hC,sC⟩ := right (2*α-π/2) ⟨by linarith [hα.1],by linarith [hα.2]⟩
  obtain ⟨D,hD,sD⟩ := right (π/2-α) ⟨by linarith [hα.2,pi_pos],by linarith [hα.1]⟩
  let index : Contact → Fin (p.n+1)
    | .p => F.earlier | .a => A | .bl => B | .top => F.top | .br => C | .d => D | .q => F.later
  let seven : SevenContacts α q :=
    ⟨index,d,hd,P0,Q0,above,sA,sB,high,sC,sD,⟨F.early_time.le,hA,hB⟩,⟨hC,hD,F.late_time.le⟩⟩
  exact ⟨q,ρ,(moved_length p ρ t).le,fun θ => (moved_gauge p ρ t α θ).symm,
    ⟨⟨seven,moved_shortest he ρ t,left,fun φ h => right φ (by simpa only [neg_div] using h)⟩⟩⟩

theorem standard_position {α : ℝ} (hα : 0≤α ∧ α≤π/2) : ShortestSweepAt α := by
  intro p hn he
  obtain ⟨F⟩ := oriented_sweep p hn he
  rcases F.unit_sign with positive|negative
  · obtain ⟨q,φ,hl,hg,hf⟩ := horizontal_frame hα (reversed p) (reversed_shortest he) (turn_over F positive) rfl
    rw [reversed_length] at hl
    refine ⟨q,φ,hl,fun θ => ?_,hf⟩
    have e := hg θ
    rwa [reversed_vertices] at e
  · exact horizontal_frame hα p he F negative

theorem eighty_degree_theorem :
    (∀ γ : Path, ∃ θ, gauge alpha80 γ.trace θ ≤ Real.sin alpha80/2*γ.length) ∧
    IsLeast (escapeSpectrum alpha80) (4*cos alpha80) ∧ escapeLength alpha80=4*cos alpha80 :=
  eighty_of_sweep (sweep_of_shortest (standard_position ⟨alpha80_range.1.le,alpha80_range.2.le⟩))

end CurvedProof
end

section
namespace CurvedProof.Curved
open Real Set
open scoped Classical

structure ForceAtom where
  angle : ℝ
  mass : ℝ

def ForceAtom.force (a : ForceAtom) : Point := a.mass • direction a.angle
def totalForce (v : List ForceAtom) : Point := (v.map ForceAtom.force).sum
def picked (v : List ForceAtom) (f : ForceAtom → Prop) : Point :=
  (v.map (fun a => if f a then a.force else 0)).sum
def walkPoint (z : Point) (v : List ForceAtom) (k : ℕ) := z+totalForce (v.take k)
def staysIn (z : Point) (v : List ForceAtom) (S : Set Point) := ∀ k, walkPoint z v k∈S
def decreasing (v : List ForceAtom) := v.Pairwise (fun a b => b.angle<a.angle)

@[simp] theorem force_append (a b : List ForceAtom) : totalForce (a++b)=totalForce a+totalForce b := by simp [totalForce]
@[simp] theorem force_cons (a : ForceAtom) (v : List ForceAtom) : totalForce (a::v)=a.force+totalForce v := by simp [totalForce]
@[simp] theorem force_nil : totalForce []=0 := rfl
@[simp] theorem picked_cons (a : ForceAtom) (v : List ForceAtom) (f : ForceAtom → Prop) :
    picked (a::v) f=(if f a then a.force else 0)+picked v f := by simp [picked]
@[simp] theorem picked_append (a b : List ForceAtom) (f : ForceAtom → Prop) :
    picked (a++b) f=picked a f+picked b f := by simp [picked]
@[simp] theorem picked_nil (f : ForceAtom → Prop) : picked [] f=0 := rfl

theorem picked_empty (v : List ForceAtom) (f : ForceAtom → Prop) (h : ∀ a∈v, ¬f a) :
    picked v f=0 := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [h a (by simp),ih (fun x hx => h x (by simp [hx]))]

theorem picked_complement (v : List ForceAtom) (f : ForceAtom → Prop) :
    picked v f+picked v (fun a => ¬f a)=totalForce v := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [force_cons,← ih]
    by_cases h : f a <;> simp [h] <;> abel

theorem stays_append {v w : List ForceAtom} {z y : Point} {S : Set Point}
    (hv : staysIn z v S) (endV : z+totalForce v=y) (hw : staysIn y w S) : staysIn z (v++w) S := by
  intro k
  by_cases h : k≤v.length
  · simpa only [walkPoint,List.take_append_of_le_length h] using hv k
  · simp only [walkPoint,List.take_append,List.take_of_length_le (le_of_not_ge h),force_append,← add_assoc,endV]
    exact hw (k-v.length)

theorem stays_single {z : Point} {a : ForceAtom} {S : Set Point} (hz : z∈S) (ha : z+a.force∈S) :
    staysIn z [a] S := by
  rintro (_|k) <;> simp_all [walkPoint]

theorem picked_threshold (v : List ForceAtom) (hs : decreasing v) (f : ForceAtom → Prop) (t : ℝ)
    (h : ∀ a∈v, (f a → t≤a.angle) ∧ (t<a.angle → f a)) :
    ∃ k, picked v f=totalForce (v.take k) := by
  induction v with
  | nil => exact ⟨0,rfl⟩
  | cons a v ih =>
    obtain ⟨order,tail⟩ := List.pairwise_cons.mp hs
    by_cases ha : f a
    · obtain ⟨k,hk⟩ := ih tail (fun b hb => h b (List.mem_cons_of_mem _ hb))
      exact ⟨k+1,by simp [ha,hk]⟩
    · have zero := picked_empty v f (by
        intro b hb hfb
        exact ha ((h a (by simp)).2 (((h b (List.mem_cons_of_mem _ hb)).1 hfb).trans_lt (order b hb))))
      exact ⟨0,by simp [ha,zero]⟩

theorem picked_interval (v : List ForceAtom) (hs : decreasing v) (f : ForceAtom → Prop) {l r : ℝ}
    (lr : l<r) (h : ∀ a∈v, (f a → a.angle∈Icc l r) ∧ (a.angle∈Ioo l r → f a)) :
    ∃ k j, picked v f=totalForce (v.take k)-totalForce (v.take j) := by
  let lo (a : ForceAtom) := l<a.angle ∨ f a
  let hi (a : ForceAtom) := r<a.angle ∨ (r=a.angle ∧ ¬f a)
  obtain ⟨k,hk⟩ := picked_threshold v hs lo l (by
    intro a ha; exact ⟨fun s => s.elim le_of_lt (fun b => ((h a ha).1 b).1),Or.inl⟩)
  obtain ⟨j,hj⟩ := picked_threshold v hs hi r (by
    intro a _; exact ⟨fun s => s.elim le_of_lt (fun b => b.1.le),Or.inl⟩)
  refine ⟨k,j,?_⟩
  rw [← hk,← hj]
  suffices split : ∀ w : List ForceAtom, (∀ a∈w, (f a → a.angle∈Icc l r) ∧ (a.angle∈Ioo l r → f a)) →
      picked w f=picked w lo-picked w hi from split v h
  intro w
  induction w with
  | nil => simp
  | cons a w ih =>
    intro ha
    have atA := ha a (by simp)
    have tailEq := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    have one : (if f a then a.force else 0) = (if lo a then a.force else 0)-(if hi a then a.force else 0) := by
      by_cases hf : f a
      · have hh := (atA.1 hf).2
        simp [lo,hi,hf,not_lt.mpr hh]
      · by_cases hl : l<a.angle
        · have hr : r≤a.angle := le_of_not_gt (fun e => hf (atA.2 ⟨hl,e⟩))
          rcases hr.eq_or_lt with e|e <;> simp [hi,lo,hf,hl,e]
        · have hr : a.angle<r := (le_of_not_gt hl).trans_lt lr
          simp [hi,lo,hf,hl,hr.ne',hr.not_gt]
    simp only [picked_cons]
    rw [one,tailEq]
    by_cases hl : lo a <;> by_cases hh : hi a <;> simp [hl,hh] <;> abel

theorem coord_prefix (v : List ForceAtom) (k : ℕ) (d : Point →+ ℝ)
    (h : ∀ a ∈ v, 0≤d a.force) :
    0≤d (totalForce (v.take k)) ∧ d (totalForce (v.take k))≤d (totalForce v) := by
  have nn (w : List ForceAtom) (hh : ∀ a∈w, 0≤d a.force) : 0≤d (totalForce w) := by
    induction w with
    | nil => simp
    | cons a w ih => rw [force_cons,map_add]; exact add_nonneg (hh _ (by simp)) (ih (fun b hb => hh _ (by simp [hb])))
  have e := congrArg (fun w => d (totalForce w)) (List.take_append_drop k v)
  simp only [force_append,map_add] at e
  exact ⟨nn _ (fun a ha => h a (List.mem_of_mem_take ha)),
    by linarith only [e,nn _ (fun a ha => h a (List.mem_of_mem_drop (i:=k) ha))]⟩

end CurvedProof.Curved
end

section
namespace CurvedProof.Curved
open Real Set CurvedProof.Algebra

def mainLow (α : ℝ) := 3*α-π/2
def mainHigh (α : ℝ) := mainLow α+arcAngle (cos α) (sin α)
def leftLow (α : ℝ) := mainLow α+(π-α)
def leftHigh (α : ℝ) := mainHigh α+(π-α)
def upperLow (α : ℝ) := 2*π-mainHigh α-α
def upperHigh (α : ℝ) := 2*π-mainLow α-α
def leftAtom (α : ℝ) := π/2+α
def middleAtom (α : ℝ) := 3*π/2-2*α

theorem packet_order {α : ℝ} (ha : ValidAngle α) :
    π/2 < middleAtom α ∧ middleAtom α < upperLow α ∧ upperLow α ≤ upperHigh α ∧
    upperHigh α < mainLow α ∧ mainLow α ≤ mainHigh α ∧ mainHigh α < leftAtom α ∧
    leftAtom α < π ∧ π < leftLow α ∧ leftLow α ≤ leftHigh α ∧ leftHigh α < 3*π/2 := by
  obtain ⟨hl,hu,_,_⟩ := valid_angle_bounds ha
  change α≤4*π/9 at hu
  obtain ⟨_,_,hd,hd'⟩ := positive_parameters ha
  dsimp [middleAtom,upperLow,upperHigh,leftLow,leftHigh,mainLow,mainHigh,leftAtom]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith [pi_gt_three]

def z0 (c s : ℝ) : Point := (0,-d0 c s)
def z1 (c s : ℝ) : Point := z0 c s+IP c s
def z4 (c s : ℝ) : Point := (-tangentX c-(IR c s).1,-tangentY c s+(IR c s).2)
def z5 (c s : ℝ) : Point := (-middleX c s,0)

theorem chord_shift (a b φ : ℝ) : chord (a+φ) (b+φ)=rotate φ (chord a b) := by
  ext <;> simp [chord,Jturn,direction,rotate,cos_add,sin_add] <;> ring

theorem main_arc_position {α : ℝ} (x : ℝ) :
    let c := cos α; let s := sin α
    (-uP c s) + chord x (mainHigh α) = Jturn (direction x) := by
  have e : Jturn (direction (mainHigh α)) = -uP (cos α) (sin α) := by
    rw [uP,tangent_direction,rotate_direction]
    rw [show mainHigh α=(3*α-π+arcAngle (cos α) (sin α))+π/2 by unfold mainHigh mainLow; ring]
    ext <;> simp [Jturn,direction,cos_add,sin_add]
  dsimp only
  rw [← e]
  ext <;> simp [chord,Jturn]
  ring

theorem main_full_chord (α : ℝ) : chord (mainLow α) (mainHigh α) =
    uP (cos α) (sin α)-uT (cos α) (sin α) := by
  have h := main_arc_position (α:=α) (mainLow α)
  have en : Jturn (direction (mainLow α))= -uT (cos α) (sin α) := by
    rw [tangent_direction,show mainLow α=(3*α-π)+π/2 by unfold mainLow; ring]
    ext <;> simp [Jturn,direction,cos_add,sin_add]
  rw [en] at h
  linear_combination (norm := abel) h

theorem full_shifted_chords (α : ℝ) :
    let c := cos α; let s := sin α
    (1/(2*c)) • chord (leftLow α) (leftHigh α)=IP c s ∧
    (1/(2*c)) • chord (upperLow α) (upperHigh α)=(-(IR c s).1,(IR c s).2) := by
  dsimp only
  constructor
  · rw [leftLow,leftHigh,chord_shift,main_full_chord]
    ext <;> simp [IP,rotate,cos_pi_sub,sin_pi_sub] <;> ring
  · have reflect (a b : ℝ) : chord (2*π-b-α) (2*π-a-α)=
        mirror (rotate (α-π) (chord a b)) := by
      ext <;> simp [chord,Jturn,rotate,mirror,direction,sin_sub,cos_sub] <;> ring
    rw [upperLow,upperHigh,reflect,main_full_chord]
    ext <;> simp [IR,mirror,rotate,sin_sub,cos_sub] <;> ring

theorem aux_vertices {α : ℝ} (ha : ValidAngle α) :
    let c := cos α; let s := sin α
    z1 c s+w c s • direction (leftAtom α)= -uP c s ∧
    -uT c s+(1/(2*c)) • chord (upperLow α) (upperHigh α)=z4 c s ∧
    z4 c s+A1 c s • direction (middleAtom α)=z5 c s ∧
    (z4 c s).2-(z0 c s).2=c*w c s ∧
    (z4 c s).2-(z1 c s).2= -(IP c s).2+c*w c s := by
  dsimp only
  let c := cos α
  let s := sin α
  have hc := (sin_cos_pos (valid_angle_bounds ha).2.2).2.ne'
  have hs := (sin_cos_pos (valid_angle_bounds ha).2.2).1.ne'
  have hv := (coarse_parameters ha).2.1.ne'
  have unit : s^2=1-c^2 := by dsimp [s,c]; linarith [sin_sq_add_cos_sq α]
  have left : direction (leftAtom α)=(-s,c) := by simp [leftAtom,s,c,direction,cos_add,sin_add]
  have mid : direction (middleAtom α)=(-2*s*c,V c) := by
    rw [show middleAtom α=(π+π/2)-2*α by unfold middleAtom; ring]
    ext <;> simp [direction,cos_sub,sin_sub,cos_add,sin_add,sin_two_mul,cos_two_mul,V,s,c]
  have hbal : (IP c s).2+(IR c s).2 = -((uP c s).2-tangentY c s) := by
    dsimp [IP,IR,uT]; field_simp [show c≠0 from hc]; ring
  have hA : V c*A1 c s=tangentY c s-(IR c s).2 := by
    dsimp [A1]; field_simp [show V c≠0 from hv]
  have hw : s*w c s=(uP c s).1+(IP c s).1 := by
    dsimp [w,A0]; field_simp [show s≠0 from hs]; ring
  have he : d0 c s-V c*A1 c s=c*w c s := by unfold d0 w V; ring
  change z1 c s+w c s • direction (leftAtom α)= -uP c s ∧ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [left]
    ext <;> simp [z1,z0] <;> linarith only [hbal,hA,hw,he]
  · rw [(full_shifted_chords α).2]
    ext <;> simp [z4,uT,sub_eq_add_neg]
  · rw [mid]
    change z4 c s + A1 c s • (-2*s*c,V c) = z5 c s
    ext <;> simp [z4,z5,middleX] <;> linarith only [hA]
  · change -tangentY c s+(IR c s).2- -d0 c s=c*w c s
    linarith only [hA,he]
  · change -tangentY c s+(IR c s).2-(-d0 c s+(IP c s).2)= -(IP c s).2+c*w c s
    linarith only [hA,he]

theorem upper_arc_disk {α τ : ℝ} (ha : ValidAngle α)
    (hτ : τ ∈ Icc 0 (arcAngle (cos α) (sin α))) :
    let c := cos α; let s := sin α
    euclideanNorm (-uT c s+(1/(2*c)) • chord (upperHigh α-τ) (upperHigh α)) ≤ 1 := by
  let c := cos α
  let q := 7*(π/2-α)
  let z := τ/2
  let β := 3*α-π
  let φ := upperHigh α-z
  let k := sin z/c
  have hc : 0<c := (sin_cos_pos (valid_angle_bounds ha).2.2).2
  have hz : 0≤z := by dsimp [z]; linarith [hτ.1]
  have hz' : z ≤ arcAngle (cos α) (sin α) := by dsimp [z]; linarith [hτ.1,hτ.2]
  have hzπ : z≤π := by linarith only [hz',(positive_parameters ha).2.2.2,pi_gt_three]
  have hk : 0≤k := div_nonneg (sin_nonneg_of_nonneg_of_le_pi hz hzπ) hc.le
  have ht := top_arc_negative ha hz hz'
  change -cos q*cos z+(1/(2*c)-sin q)*sin z<0 at ht
  have hcos : cos φ*cos β+sin φ*sin β=cos (q-z) := by
    rw [← cos_sub,show φ-β=q-z by dsimp [φ,β,q,upperHigh,mainLow]; ring]
  have he : (1/(2*c)) • chord (upperHigh α-τ) (upperHigh α)= k • direction φ := by
    rw [chord_midpoint,smul_smul,
      show (upperHigh α-(upperHigh α-τ))/2=z by dsimp [z]; ring,
      show (upperHigh α-τ+upperHigh α)/2=φ by dsimp [φ,z]; ring]
    congr 1; dsimp [k]; ring
  dsimp only
  change euclideanNorm (-uT (cos α) (sin α)+(1/(2*c)) • _)≤1
  rw [he,tangent_direction]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [norm_sq]
  change (-cos β+k*cos φ)^2+(-sin β+k*sin φ)^2≤1^2
  have formula : (-cos β+k*cos φ)^2+(-sin β+k*sin φ)^2 - 1 =
      2*k*(-cos q*cos z+(1/(2*c)-sin q)*sin z) := by
    have algebra : (-cos β+k*cos φ)^2+(-sin β+k*sin φ)^2-1=k^2-2*k*cos (q-z) := by
      linear_combination (cos_sq_add_sin_sq β) + k^2*(cos_sq_add_sin_sq φ) - 2*k*hcos
    rw [algebra,cos_sub]
    dsimp [k]
    field_simp [hc.ne']; ring
  linarith only [formula,mul_nonpos_of_nonneg_of_nonpos (show 0≤2*k by positivity) ht.le]

end CurvedProof.Curved
end

section
namespace CurvedProof
open Real Set Filter

theorem gauge_continuous {K : Set Point} (hK : IsCompact K) (α : ℝ) : Continuous (gauge α K) := by
  have cont (u : Point) : Continuous (fun θ : ℝ => support K (rotate (-θ) u)) := by
    apply hK.continuous_sSup (f := fun θ x => dot (rotate (-θ) u) x)
    change Continuous (fun t : ℝ × Point => dot (rotate (-t.1) u) t.2)
    unfold dot rotate
    fun_prop
  exact ((cont _).add (cont _)).add (continuous_const.mul (cont _))

theorem gauge_attains_min {K : Set Point} (hK : IsCompact K) (α : ℝ) :
    ∃ θ, ∀ x, gauge α K θ ≤ gauge α K x := by
  obtain ⟨θ,_,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show -(2*π) ≤ 0 by linarith [pi_pos])) (gauge_continuous hK α).continuousOn
  refine ⟨θ,?_⟩
  intro x
  obtain ⟨φ,hφ,he⟩ := rotation_one_turn (-x)
  have h := hmin (show -φ ∈ Icc (-(2*π)) 0 from ⟨by linarith [hφ.2],by linarith [hφ.1]⟩)
  change gauge α K θ ≤ gauge α K (-φ) at h
  simpa only [gauge,neg_neg,he] using h

namespace Curved

def meshMid (α : ℝ) (n : ℕ) (i : Fin (n+1)) :=
  3*α-π/2+((i.val:ℝ)+1/2)*arcAngle (cos α) (sin α)/((n:ℝ)+1)

def meshWeight (α : ℝ) (n : ℕ) :=
  sin (arcAngle (cos α) (sin α)/(2*((n:ℝ)+1)))/cos α

def meshReading (α : ℝ) (p : Polygon) (n : ℕ) :=
  let c := cos α; let s := sin α; let G := gauge α p.vertices
  A0 c s*G 0+A1 c s*(G (π-α)+G (π+α))+
    ∑ i : Fin (n+1), meshWeight α n*(G (3*π/2-meshMid α n i)+G (π/2+meshMid α n i))

def meshMass (α : ℝ) (n : ℕ) :=
  let c := cos α; let s := sin α
  A0 c s+2*A1 c s+2*((n:ℝ)+1)*meshWeight α n

theorem mesh_weight_nonneg {α : ℝ} (ha : ValidAngle α) (n : ℕ) : 0 ≤ meshWeight α n := by
  obtain ⟨_,_,hd,hmax⟩ := positive_parameters ha
  let x := arcAngle (cos α) (sin α)
  change 0 ≤ x at hd
  change x < 0.128 at hmax
  have hn : 0 < 2*((n:ℝ)+1) := by positivity
  have hup : x/(2*((n:ℝ)+1)) ≤ π := (div_le_iff₀ hn).mpr (by
    nlinarith only [hmax,Real.pi_gt_three,mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) n)])
  exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi (div_nonneg hd hn.le) hup) (sin_cos_pos (valid_angle_bounds ha).2.2).2.le

theorem mesh_average_bound {α : ℝ} (ha : ValidAngle α) (p : Polygon) {θ : ℝ}
    (hθ : ∀ x, gauge α p.vertices θ ≤ gauge α p.vertices x) (n : ℕ) :
    meshMass α n*gauge α p.vertices θ ≤ meshReading α p n := by
  obtain ⟨a,b,_,_,_,_⟩ := weight_and_length ha
  let m := gauge α p.vertices θ
  let G := gauge α p.vertices
  have wk := mesh_weight_nonneg ha n
  have hc (i : Fin (n+1)) : meshWeight α n*(m+m) ≤ meshWeight α n*
      (G (3*π/2-meshMid α n i)+G (π/2+meshMid α n i)) :=
    mul_le_mul_of_nonneg_left (add_le_add (hθ _) (hθ _)) wk
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add_one] at hsum
  dsimp only [meshMass,meshReading]
  change _*m ≤ _+_+∑ i, meshWeight α n*(G _+G _)
  linarith only [hsum,mul_le_mul_of_nonneg_left (hθ 0) a.le,
    mul_le_mul_of_nonneg_left (add_le_add (hθ (π-α)) (hθ (π+α))) b.le]

theorem mesh_mass_limit (α : ℝ) :
    Tendsto (meshMass α) atTop (nhds (W (cos α) (sin α))) := by
  let δ := arcAngle (cos α) (sin α)
  let x (n : ℕ) := δ/(2*((n:ℝ)+1))
  have h0 : Tendsto x atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := δ/2)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [x,mul_zero,show ∀ n : ℕ, δ/2*(1/((n:ℝ)+1))=δ/(2*((n:ℝ)+1)) by
      intro n; rw [div_mul_eq_div_div]; ring] using h
  have h := continuous_sinc.continuousAt.tendsto.comp h0
  simp only [sinc_zero] at h
  have step (n : ℕ) : 2*((n:ℝ)+1)*meshWeight α n=δ/cos α*sinc (x n) := by
    have si (y : ℝ) : sin y=y*sinc y := by
      by_cases hy : y=0
      · simp [hy]
      · rw [sinc_of_ne_zero hy]; field_simp
    change 2*((n:ℝ)+1)*(sin (x n)/cos α)=_
    rw [si]
    dsimp only [x]
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    rw [div_mul_eq_div_div]
    field_simp [hn]
  have limit : Tendsto (fun n => A0 (cos α) (sin α)+2*A1 (cos α) (sin α)+δ/cos α*sinc (x n)) atTop
      (nhds (A0 (cos α) (sin α)+2*A1 (cos α) (sin α)+δ/cos α*1)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul h)
  rw [show meshMass α = fun n => A0 (cos α) (sin α)+2*A1 (cos α) (sin α)+δ/cos α*sinc (x n) by
    funext n; unfold meshMass; rw [step n]]
  simpa only [W,mul_one,δ] using limit

theorem ordinary_of_mesh {α : ℝ} (ha : ValidAngle α) (p : Polygon)
    (hb : ∀ n, meshReading α p n ≤ p.length) :
    ∃ θ, W (cos α) (sin α)*gauge α p.vertices θ ≤ p.length := by
  obtain ⟨θ,hθ⟩ := gauge_attains_min (K := p.vertices) (finite_range _).isCompact α
  exact ⟨θ,le_of_tendsto_of_tendsto' ((mesh_mass_limit α).mul_const _)
    tendsto_const_nhds (fun n => (mesh_average_bound ha p hθ n).trans (hb n))⟩

end Curved
end CurvedProof
end

section
namespace CurvedProof.Curved
open Real Set
open CurvedProof.Algebra

def arcCell (q h d : ℝ) (i : ℕ) : ForceAtom := ⟨q-((i:ℝ)+1/2)*h,d*(2*sin (h/2))⟩
def arcCells (q h d : ℝ) (N : ℕ) := (List.range N).map (arcCell q h d)
def meshStep (α : ℝ) (n : ℕ) := arcAngle (cos α) (sin α)/((n:ℝ)+1)
def packet (α q d : ℝ) (n : ℕ) := arcCells q (meshStep α n) d (n+1)

theorem arcCell_force (q h d : ℝ) (i : ℕ) :
    (arcCell q h d i).force = d • chord (q-((i:ℝ)+1)*h) (q-(i:ℝ)*h) := by
  rw [chord_midpoint,smul_smul]
  simp only [arcCell,ForceAtom.force]
  rw [show (q-(i:ℝ)*h-(q-((i:ℝ)+1)*h))/2=h/2 by ring,
    show (q-((i:ℝ)+1)*h+(q-(i:ℝ)*h))/2=q-((i:ℝ)+1/2)*h by ring]

theorem arcCells_force (q h d : ℝ) (N : ℕ) :
    totalForce (arcCells q h d N)=d • chord (q-(N:ℝ)*h) q := by
  induction N with
  | zero => simp [arcCells,chord,Jturn]; rfl
  | succ N ih =>
    rw [arcCells,List.range_succ,List.map_append,force_append]
    change totalForce (arcCells q h d N)+totalForce [arcCell q h d N]=_
    rw [ih,force_cons,force_nil,add_zero,arcCell_force,add_comm,← smul_add,chord_add,Nat.cast_add_one]

theorem arcCells_take (q h d : ℝ) (N k : ℕ) :
    totalForce ((arcCells q h d N).take k)=d • chord (q-(min k N:ℕ)*h) q := by
  simp only [arcCells,← List.map_take,List.take_range]
  exact arcCells_force q h d (min k N)

theorem arcCells_decreasing (q d : ℝ) {h : ℝ} (hh : 0<h) (N : ℕ) : decreasing (arcCells q h d N) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp only [arcCells,List.getElem_map,List.getElem_range,arcCell]
  have ht := mul_lt_mul_of_pos_right (show (i:ℝ)+1/2<(j:ℝ)+1/2 by linarith [show (i:ℝ)<j by exact_mod_cast lt]) hh
  linarith

theorem arc_positive_before_eighty {α : ℝ} (ha : ValidAngle α) (hlt : α<alpha80) :
    0<arcAngle (cos α) (sin α) := by
  obtain ⟨_,_,lo,up⟩ := interval_cosine ha
  have lepi : alpha80 ≤ π := by linarith [alpha80_range.2,pi_pos]
  have hc := cos_lt_cos_of_nonneg_of_le_pi (valid_angle_bounds ha).2.2.1.le lepi hlt
  have hF := cubic_antitone (show cos alpha80∈Ico 0 (1/2:ℝ) from
    ⟨by linarith [angle80_bounds.1],by linarith [angle80_bounds.2.1]⟩)
    (show cos α∈Ico 0 (1/2:ℝ) from ⟨by linarith,by linarith⟩) hc
  rw [cos80_cubic] at hF
  have b := coarse_parameters ha
  have rat := factored_ratio (by linarith [sin_sq_add_cos_sq α] : (sin α)^2=1-(cos α)^2) b.2.1.ne'
  have neg : -sin α<0 := by linarith [b.1]
  exact mul_pos (by norm_num) (arctan_pos.mpr (rat ▸ div_pos (mul_pos_of_neg_of_neg neg hF) (by linarith [b.2.2.1])))

theorem packet_width (α : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*meshStep α n=arcAngle (cos α) (sin α) := by
  dsimp [meshStep]; field_simp

theorem packet_data {α q d : ℝ} (ha : ValidAngle α) (hd : 0 ≤ d) (n : ℕ) :
    let δ := arcAngle (cos α) (sin α)
    (∀ a ∈ packet α q d n, q-δ ≤ a.angle ∧ a.angle ≤ q ∧ 0 ≤ a.mass) ∧
    totalForce (packet α q d n)=d • chord (q-δ) q ∧
    (∀ k, ∃ τ ∈ Icc 0 δ, totalForce ((packet α q d n).take k)=d • chord (q-τ) q) := by
  let δ := arcAngle (cos α) (sin α)
  let h := meshStep α n
  have z : 0 ≤ δ := (positive_parameters ha).2.2.1
  have pos : 0 ≤ h := div_nonneg z (by positivity)
  have wid : ((n:ℝ)+1)*h=δ := packet_width α n
  have hh : h ≤ δ := by nlinarith only [wid,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) pos]
  have si : 0 ≤ sin (h/2) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith [hh,(positive_parameters ha).2.2.2,pi_gt_three])
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have less : i<n+1 := List.mem_range.mp hi
    have up := mul_le_mul_of_nonneg_right (show (i:ℝ)+1/2 ≤ (n:ℝ)+1 by
      have : (i:ℝ) ≤ n := by exact_mod_cast (show i ≤ n by omega)
      linarith) pos
    have lo : 0 ≤ ((i:ℝ)+1/2)*h := by positivity
    change q-δ ≤ q-((i:ℝ)+1/2)*h ∧ q-((i:ℝ)+1/2)*h ≤ q ∧ 0 ≤ d*(2*sin (h/2))
    exact ⟨by linarith,by linarith,mul_nonneg hd (by linarith)⟩
  · simp only [packet,arcCells_force,Nat.cast_add_one,packet_width]
  · intro k
    let m := min k (n+1)
    have le : (m:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (min_le_right k (n+1))
    exact ⟨(m:ℝ)*h,⟨mul_nonneg (Nat.cast_nonneg _) pos,(mul_le_mul_of_nonneg_right le pos).trans_eq wid⟩,
      arcCells_take _ _ _ _ _⟩

def sideScale (α : ℝ) := 1/(2*cos α)
def packetP (α : ℝ) (n : ℕ) := packet α (leftHigh α) (sideScale α) n
def packetM (α : ℝ) (n : ℕ) := packet α (mainHigh α) 1 n
def packetT (α : ℝ) (n : ℕ) := packet α (upperHigh α) (sideScale α) n
def atomA (α : ℝ) : ForceAtom := ⟨leftAtom α,w (cos α) (sin α)⟩
def atomB (α : ℝ) : ForceAtom := ⟨middleAtom α,A1 (cos α) (sin α)⟩
def risingPackets (α : ℝ) (n : ℕ) := [atomA α]++(packetM α n++packetT α n)
def smallPackets (α : ℝ) (n : ℕ) := packetP α n++risingPackets α n
def leftPackets (α : ℝ) (n : ℕ) := smallPackets α n++[atomB α]

theorem packet_windows (α : ℝ) :
    let δ := arcAngle (cos α) (sin α)
    leftHigh α-δ=leftLow α ∧ mainHigh α-δ=mainLow α ∧ upperHigh α-δ=upperLow α := by
  dsimp [leftHigh,leftLow,mainHigh,upperHigh,upperLow]
  constructor <;> [ring; constructor <;> ring]

theorem packet_ranges {α : ℝ} (ha : ValidAngle α) (n : ℕ) :
    (∀ a∈packetP α n, a.angle∈Icc (leftLow α) (leftHigh α) ∧ 0 ≤ a.mass) ∧
    (∀ a∈packetM α n, a.angle∈Icc (mainLow α) (mainHigh α) ∧ 0 ≤ a.mass) ∧
    (∀ a∈packetT α n, a.angle∈Icc (upperLow α) (upperHigh α) ∧ 0 ≤ a.mass) := by
  have den : 0 ≤ sideScale α := div_nonneg (by norm_num) (by linarith [(sin_cos_pos (valid_angle_bounds ha).2.2).2])
  obtain ⟨p,m,t⟩ := packet_windows α
  refine ⟨fun a ha' => ?_,fun a ha' => ?_,fun a ha' => ?_⟩
  · obtain ⟨h₁,h₂,h₃⟩ := (packet_data ha den n).1 a ha'
    exact ⟨⟨p ▸ h₁,h₂⟩,h₃⟩
  · obtain ⟨h₁,h₂,h₃⟩ := (packet_data ha (by norm_num : (0:ℝ) ≤ 1) n).1 a ha'
    exact ⟨⟨m ▸ h₁,h₂⟩,h₃⟩
  · obtain ⟨h₁,h₂,h₃⟩ := (packet_data ha den n).1 a ha'
    exact ⟨⟨t ▸ h₁,h₂⟩,h₃⟩

theorem packet_sorted {α : ℝ} (ha : ValidAngle α) (hlt : α<alpha80) (n : ℕ) :
    decreasing (leftPackets α n) ∧ ∀ a∈leftPackets α n, π/2<a.angle ∧ a.angle<3*π/2 := by
  obtain ⟨hm,hmt,ht,htm,hmain,hma,haπ,hπp,hp,hpb⟩ := packet_order ha
  obtain ⟨rp,rm,rt⟩ := packet_ranges ha n
  have step : 0 < meshStep α n := div_pos (arc_positive_before_eighty ha hlt) (by positivity)
  have ord (q d : ℝ) : decreasing (packet α q d n) := arcCells_decreasing q d step (n+1)
  have aAngle : (atomA α).angle=leftAtom α := rfl
  have bAngle : (atomB α).angle=middleAtom α := rfl
  have ranges (a : ForceAtom) (mem : a∈leftPackets α n) : π/2<a.angle ∧ a.angle<3*π/2 := by
    simp only [leftPackets,smallPackets,risingPackets,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with (((pa | (e | (ma|ta))) | e))
    · have := (rp a pa).1; constructor <;> linarith [this.1,this.2]
    · subst a; rw [aAngle]; constructor <;> linarith
    · have := (rm a ma).1; constructor <;> linarith [this.1,this.2]
    · have := (rt a ta).1; constructor <;> linarith [this.1,this.2]
    · subst a; rw [bAngle]; constructor <;> linarith
  refine ⟨?_,ranges⟩
  have cross (a b : ForceAtom) := fun (ha' : a∈packetM α n) (hb' : b∈packetT α n) =>
    ((rt b hb').1.2.trans_lt htm).trans_le (rm a ha').1.1
  have mt : decreasing (packetM α n++packetT α n) := List.pairwise_append.mpr
    ⟨ord _ _,ord _ _,fun a ha' b hb' => cross a b ha' hb'⟩
  have rise : decreasing (risingPackets α n) := by
    apply List.pairwise_cons.mpr
    refine ⟨?_,mt⟩
    intro a h; rw [aAngle]
    change a∈packetM α n++packetT α n at h
    rcases List.mem_append.mp h with m|t
    · exact (rm a m).1.2.trans_lt hma
    · exact (rt a t).1.2.trans_lt (htm.trans_le (hmain.trans hma.le))
  have small : decreasing (smallPackets α n) := by
    apply List.pairwise_append.mpr
    refine ⟨ord _ _,rise,?_⟩
    intro a ap b br
    have lower := (rp a ap).1.1
    change b∈atomA α::(packetM α n++packetT α n) at br
    rcases List.mem_cons.mp br with e|e
    · subst b; rw [aAngle]; linarith
    · rcases List.mem_append.mp e with h|h
      · have upper := (rm b h).1.2; linarith
      · have upper := (rt b h).1.2; linarith
  apply List.pairwise_append.mpr
  refine ⟨small,by simp,?_⟩
  intro a am b bm
  have e : b=atomB α := by simpa using bm
  subst b; rw [bAngle]
  simp only [smallPackets,risingPackets,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at am
  rcases am with p|(e|(m|t))
  · have low := (rp a p).1.1; linarith
  · subst a; rw [aAngle]; linarith
  · have low := (rm a m).1.1; linarith
  · exact hmt.trans_le (rt a t).1.1

end CurvedProof.Curved
end

section
namespace CurvedProof.Curved
open Real Set

def smallBox (α : ℝ) : Set Point :=
  let c := cos α; let s := sin α
  {x | (z4 c s).1 ≤ x.1 ∧ x.1 ≤ 0 ∧ (z1 c s).2 ≤ x.2 ∧ x.2 ≤ (z4 c s).2}

theorem packet_ends {α : ℝ} (ha : ValidAngle α) (n : ℕ) :
    let c := cos α; let s := sin α
    z0 c s+totalForce (packetP α n)=z1 c s ∧
    z1 c s+(atomA α).force= -uP c s ∧
    (-uP c s)+totalForce (packetM α n)= -uT c s ∧
    (-uT c s)+totalForce (packetT α n)=z4 c s ∧
    z4 c s+(atomB α).force=z5 c s := by
  have den : 0 ≤ sideScale α := div_nonneg (by norm_num) (by linarith [(sin_cos_pos (valid_angle_bounds ha).2.2).2])
  obtain ⟨p,m,t⟩ := packet_windows α
  obtain ⟨a,b,c,_⟩ := aux_vertices ha
  dsimp only
  refine ⟨?_,a,?_,?_,c⟩
  · rw [packetP,(packet_data ha den n).2.1,p]
    exact congrArg (z0 (cos α) (sin α)+·) (full_shifted_chords α).1
  · rw [packetM,(packet_data ha (by norm_num : (0:ℝ) ≤ 1) n).2.1,m,one_smul,main_full_chord]
    abel
  · rwa [packetT,(packet_data ha den n).2.1,t]

theorem compound_ends {α : ℝ} (ha : ValidAngle α) (n : ℕ) :
    let c := cos α; let s := sin α
    z1 c s+totalForce (risingPackets α n)=z4 c s ∧
    z0 c s+totalForce (smallPackets α n)=z4 c s ∧
    z0 c s+totalForce (leftPackets α n)=z5 c s := by
  obtain ⟨p,a,m,t,b⟩ := packet_ends ha n
  dsimp only
  have rise : z1 (cos α) (sin α)+totalForce (risingPackets α n)=z4 (cos α) (sin α) := by
    simp only [risingPackets,force_append,force_cons,force_nil,add_zero,← add_assoc,a,m,t]
  have small : z0 (cos α) (sin α)+totalForce (smallPackets α n)=z4 (cos α) (sin α) := by
    rw [smallPackets,force_append,← add_assoc,p,rise]
  exact ⟨rise,small,by simp only [leftPackets,force_append,force_cons,force_nil,add_zero,← add_assoc,small,b]⟩

theorem packet_signs {α : ℝ} (ha : ValidAngle α) (n : ℕ) :
    (∀ a∈smallPackets α n, a.force.1 ≤ 0) ∧
    (∀ a∈packetP α n, a.force.2 ≤ 0) ∧
    (∀ a∈risingPackets α n, 0 ≤ a.force.2) := by
  obtain ⟨hm,hmt,ht,htm,hmain,hma,haπ,hπp,hp,hpb⟩ := packet_order ha
  obtain ⟨rp,rm,rt⟩ := packet_ranges ha n
  have wa : 0 ≤ (atomA α).mass := by
    obtain ⟨a,b,_⟩ := weight_and_length ha
    have c := (sin_cos_pos (valid_angle_bounds ha).2.2).2
    change 0 ≤ A0 _ _+2*cos α*A1 _ _; positivity
  have rise (a : ForceAtom) (h : a∈risingPackets α n) : π/2 ≤ a.angle ∧ a.angle ≤ π ∧ 0 ≤ a.mass := by
    change a∈atomA α::(packetM α n++packetT α n) at h
    rcases List.mem_cons.mp h with e|h
    · subst a; change π/2 ≤ leftAtom α ∧ leftAtom α ≤ π ∧ _
      exact ⟨by linarith,haπ.le,wa⟩
    · rcases List.mem_append.mp h with m|t
      · obtain ⟨⟨h₁,h₂⟩,w⟩ := rm a m
        exact ⟨by linarith,by linarith,w⟩
      · obtain ⟨⟨h₁,h₂⟩,w⟩ := rt a t
        exact ⟨by linarith,by linarith,w⟩
  refine ⟨?_,?_,?_⟩
  · intro a h
    have bound : π/2 ≤ a.angle ∧ a.angle ≤ π+π/2 ∧ 0 ≤ a.mass := by
      rcases List.mem_append.mp h with p|r
      · obtain ⟨⟨h₁,h₂⟩,w⟩ := rp a p
        exact ⟨by linarith [pi_pos],by linarith,w⟩
      · obtain ⟨h₁,h₂,w⟩ := rise a r
        exact ⟨h₁,by linarith [pi_pos],w⟩
    exact mul_nonpos_of_nonneg_of_nonpos bound.2.2 (cos_nonpos_of_pi_div_two_le_of_le bound.1 bound.2.1)
  · intro a h
    obtain ⟨⟨h₁,h₂⟩,w⟩ := rp a h
    have si := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ a.angle-π by linarith) (by linarith [pi_pos])
    rw [sin_sub_pi] at si
    exact mul_nonpos_of_nonneg_of_nonpos w (show sin a.angle ≤ 0 by linarith)
  · intro a h
    obtain ⟨h₁,h₂,w⟩ := rise a h
    exact mul_nonneg w (sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos]) h₂)

theorem small_in_box {α : ℝ} (ha : ValidAngle α) (n : ℕ) :
    staysIn (z0 (cos α) (sin α)) (smallPackets α n) (smallBox α) := by
  let c := cos α; let s := sin α
  obtain ⟨xs,pdown,rup⟩ := packet_signs ha n
  obtain ⟨rise,small,_⟩ := compound_ends ha n
  have pend := (packet_ends ha n).1
  have above : (z0 c s).2 ≤ (z4 c s).2 := by
    obtain ⟨_,_,_,h,_⟩ := aux_vertices ha
    obtain ⟨a,b,_⟩ := weight_and_length ha
    have hc := (sin_cos_pos (valid_angle_bounds ha).2.2).2
    have wpos : 0 ≤ w c s := by dsimp [w,c,s]; positivity
    linarith only [h,mul_nonneg (show 0 ≤ c from hc.le) wpos]
  let Y : Set Point := {x | (z1 c s).2 ≤ x.2 ∧ x.2 ≤ (z4 c s).2}
  have yP : staysIn (z0 c s) (packetP α n) Y := by
    intro k
    obtain ⟨h₁,h₂⟩ := coord_prefix (packetP α n) k (-(AddMonoidHom.snd ℝ ℝ))
      (fun a ha' => neg_nonneg.mpr (pdown a ha'))
    change 0 ≤ -(totalForce ((packetP α n).take k)).2 at h₁
    change -(totalForce ((packetP α n).take k)).2 ≤ -(totalForce (packetP α n)).2 at h₂
    have ey := congrArg Prod.snd pend
    change (z0 c s).2+_=(z1 c s).2 at ey
    change _ ≤ (z0 c s).2+(totalForce ((packetP α n).take k)).2 ∧ (z0 c s).2+(totalForce ((packetP α n).take k)).2 ≤ (z4 c s).2
    constructor <;> linarith only [h₁,h₂,above,ey]
  have yR : staysIn (z1 c s) (risingPackets α n) Y := by
    intro k
    obtain ⟨h₁,h₂⟩ := coord_prefix (risingPackets α n) k (AddMonoidHom.snd ℝ ℝ) rup
    have ey := congrArg Prod.snd rise
    change (z1 c s).2+(totalForce (risingPackets α n)).2=(z4 c s).2 at ey
    change 0 ≤ (totalForce ((risingPackets α n).take k)).2 at h₁
    change (totalForce ((risingPackets α n).take k)).2 ≤ (totalForce (risingPackets α n)).2 at h₂
    change _ ≤ (z1 c s).2+(totalForce ((risingPackets α n).take k)).2 ∧ (z1 c s).2+(totalForce ((risingPackets α n).take k)).2 ≤ (z4 c s).2
    constructor <;> linarith only [h₁,h₂,ey]
  have allY := stays_append yP pend yR
  intro k
  obtain ⟨h₁,h₂⟩ := coord_prefix (smallPackets α n) k (-(AddMonoidHom.fst ℝ ℝ)) (fun a ha' => neg_nonneg.mpr (xs a ha'))
  change 0 ≤ -(totalForce ((smallPackets α n).take k)).1 at h₁
  change -(totalForce ((smallPackets α n).take k)).1 ≤ -(totalForce (smallPackets α n)).1 at h₂
  have ex := congrArg Prod.fst small
  change 0+(totalForce (smallPackets α n)).1=(z4 c s).1 at ex
  have yy := allY k
  change (z4 c s).1 ≤ 0+(totalForce ((smallPackets α n).take k)).1 ∧ 0+(totalForce ((smallPackets α n).take k)).1 ≤ 0 ∧ _
  exact ⟨by linarith only [ex,h₂],by linarith only [h₁],yy⟩

theorem box_difference {α : ℝ} (ha : ValidAngle α) {v w : Point} (hv : v∈smallBox α) (hw : w∈smallBox α) :
    euclideanNorm (v-w) ≤ 1 := by
  let c := cos α; let s := sin α
  let B := tangentX c+(IR c s).1
  let H := -(IP c s).2+c*Curved.w c s
  obtain ⟨_,_,_,_,_,_,_,dia⟩ := small_rectangle ha
  change B^2+H^2<1973/2000 at dia
  have y := (aux_vertices ha).2.2.2.2
  change (z4 c s).2-(z1 c s).2=H at y
  obtain ⟨v₁,v₂,v₃,v₄⟩ := hv
  obtain ⟨w₁,w₂,w₃,w₄⟩ := hw
  have xb : (z4 c s).1= -B := by dsimp [z4,B]; ring
  have sx : (v.1-w.1)^2 ≤ B^2 := sq_le_sq' (by linarith only [v₁,w₂,xb]) (by linarith only [v₂,w₁,xb])
  have sy : (v.2-w.2)^2 ≤ H^2 := sq_le_sq' (by linarith only [v₃,w₄,y]) (by linarith only [v₄,w₃,y])
  apply le_of_sq_le_sq _ (by norm_num); rw [norm_sq]
  change (v.1-w.1)^2+(v.2-w.2)^2 ≤ 1^2
  linarith

theorem packets_in_disk {α : ℝ} (ha : ValidAngle α) (n : ℕ) :
    staysIn (z0 (cos α) (sin α)) (leftPackets α n) {x | euclideanNorm x ≤ 1} := by
  let c := cos α; let s := sin α
  let disk : Set Point := {x | euclideanNorm x ≤ 1}
  have hc := (sin_cos_pos (valid_angle_bounds ha).2.2).2
  have den : 0 ≤ sideScale α := div_nonneg (by norm_num) (by linarith)
  obtain ⟨p,a,m,t,b⟩ := packet_ends ha n
  obtain ⟨_,_,rad,rest⟩ := small_rectangle ha
  have zid : z1 c s=IP c s-(0,d0 c s) := by ext <;> simp [z1,z0,sub_eq_add_neg,add_comm]
  have d₁ : z1 c s∈disk := (zid ▸ rad.le : euclideanNorm (z1 c s) ≤ 1)
  have dP : staysIn (z0 c s) (packetP α n) disk := by
    obtain ⟨xs,ys,_⟩ := packet_signs ha n
    have xP (a) (h : a∈packetP α n) := xs a (List.mem_append_left _ h)
    intro k
    let v := totalForce ((packetP α n).take k)
    let endV := totalForce (packetP α n)
    obtain ⟨x₁,x₂⟩ := coord_prefix (packetP α n) k (-(AddMonoidHom.fst ℝ ℝ)) (fun a h => neg_nonneg.mpr (xP a h))
    obtain ⟨y₁,y₂⟩ := coord_prefix (packetP α n) k (-(AddMonoidHom.snd ℝ ℝ)) (fun a h => neg_nonneg.mpr (ys a h))
    change 0 ≤ -v.1 at x₁; change -v.1 ≤ -endV.1 at x₂
    change 0 ≤ -v.2 at y₁; change -v.2 ≤ -endV.2 at y₂
    have zY : (z0 c s).2 ≤ 0 := neg_nonpos.mpr (small_rectangle ha).1.le
    have ex := congrArg Prod.fst p; have ey := congrArg Prod.snd p
    change 0+endV.1=(z1 c s).1 at ex
    change (z0 c s).2+endV.2=(z1 c s).2 at ey
    have sx : (0+v.1)^2 ≤ (z1 c s).1^2 := by
      nlinarith only [mul_self_le_mul_self x₁ (show -v.1 ≤ -(z1 c s).1 by linarith)]
    have sy : ((z0 c s).2+v.2)^2 ≤ (z1 c s).2^2 := by
      nlinarith only [mul_self_le_mul_self (show 0 ≤ -((z0 c s).2+v.2) by linarith)
        (show -((z0 c s).2+v.2) ≤ -(z1 c s).2 by linarith)]
    change euclideanNorm (z0 c s+v) ≤ 1
    apply le_trans _ d₁; apply le_of_sq_le_sq _ (euclideanNorm_nonneg _); rw [norm_sq,norm_sq]
    exact add_le_add sx sy
  have de : -uP c s∈disk := by change euclideanNorm (-uP c s) ≤ 1; rw [euclideanNorm_neg]; exact (tangent_junctions ha).2.1.le
  have dM : staysIn (-uP c s) (packetM α n) disk := by
    intro k
    obtain ⟨τ,_,hτ⟩ := (packet_data (q:=mainHigh α) ha (by norm_num : (0:ℝ) ≤ 1) n).2.2 k
    change euclideanNorm (-uP c s+totalForce ((packetM α n).take k)) ≤ 1
    rw [packetM,hτ,one_smul,main_arc_position]
    unfold euclideanNorm
    simp [Jturn,direction,add_comm]
  have dT : staysIn (-uT c s) (packetT α n) disk := by
    intro k
    obtain ⟨τ,ht,hτ⟩ := (packet_data (q:=upperHigh α) ha den n).2.2 k
    change euclideanNorm (-uT c s+totalForce ((packetT α n).take k)) ≤ 1
    rw [packetT,hτ]; exact upper_arc_disk ha ht
  have dr := stays_append (stays_single d₁ (a ▸ de)) (by simpa using a) (stays_append dM m dT)
  have ds : staysIn (z0 c s) (smallPackets α n) disk := stays_append dP p dr
  have d₄ : z4 c s∈disk := by
    have e := (compound_ends ha n).2.1
    have h := ds (smallPackets α n).length
    change z0 c s+totalForce (smallPackets α n)=z4 c s at e
    simpa only [walkPoint,List.take_length,e] using h
  have d₅ : z5 c s∈disk := by
    change sqrt ((-middleX c s)^2+0^2) ≤ 1
    simpa [c,s,abs_of_pos (middle_touches_iff ha).1] using (middle_touches_iff ha).2.1
  exact stays_append ds (compound_ends ha n).2.1 (stays_single d₄ (b ▸ d₅))

end CurvedProof.Curved
end

section
namespace CurvedProof
open Real Set

theorem support_pair_only {p : Polygon} (he : IsShortestVertexVisit p) {i j k : Fin (p.n+1)}
    (hij : i≠j) {θ : ℝ} (hi : SupportsAt p i θ) (hj : SupportsAt p j θ) (hk : SupportsAt p k θ) :
    k=i ∨ k=j := by
  by_contra! h
  have nz := extreme_triple_determinant p he hij h.1 h.2
  let U := p.vertex j-p.vertex i
  let V := p.vertex k-p.vertex i
  have u : dot (direction θ) U=0 := by dsimp [U]; rw [dot_sub,le_antisymm (hi j) (hj i),sub_self]
  have v : dot (direction θ) V=0 := by dsimp [V]; rw [dot_sub,le_antisymm (hi k) (hk i),sub_self]
  have eq : determinant U V = dot (direction θ) U*determinant (direction θ) V-
      dot (direction θ) V*determinant (direction θ) U := by
    dsimp [determinant,dot,direction]
    linear_combination -(U.1*V.2-U.2*V.1)*(cos_sq_add_sin_sq θ)
  exact nz (eq.trans (by rw [u,v]; ring))

theorem interior_support_index {p : Polygon} (he : IsShortestVertexVisit p)
    (B : Finset (Fin (p.n+1))) {l r θ : ℝ} (arc : Ioo l r ⊆ normalsOn p B)
    (inθ : θ∈Ioo l r) {j : Fin (p.n+1)} (hj : SupportsAt p j θ) : j∈B := by
  by_contra out
  let w := min (min (θ-l) (r-θ)) π
  have hw : 0<w := lt_min (lt_min (sub_pos.mpr inθ.1) (sub_pos.mpr inθ.2)) pi_pos
  have wl : w ≤ θ-l := (min_le_left _ _).trans (min_le_left _ _)
  have wr : w ≤ r-θ := (min_le_left _ _).trans (min_le_right _ _)
  have wp : w ≤ π := min_le_right _ _
  obtain ⟨i,hi,si,x,hx,sx⟩ := one_sided_label p B (b:=θ) (e:=1) hw (fun t ht =>
    arc ⟨by linarith [ht.1,inθ.1],by linarith [ht.2]⟩)
  obtain ⟨k,hk,sk,y,hy,sy⟩ := one_sided_label p B (b:=θ) (e:= -1) hw (fun t ht =>
    arc ⟨by linarith [ht.2],by linarith [ht.1,inθ.2]⟩)
  have ij : i≠j := fun h => out (h ▸ hi)
  have ki := (support_pair_only he ij si hj sk).resolve_right (fun kj => out (kj ▸ hk))
  subst k
  have tie := le_antisymm (hj i) (si j)
  have a := sx j
  have b := sy j
  simp only [direction_add_basis,one_mul,neg_one_mul,cos_neg,sin_neg,tie] at a b
  let u := perpendicular (direction θ)
  have pos := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_le wp)
  have pos' := sin_pos_of_pos_of_lt_pi hy.1 (hy.2.trans_le wp)
  have h₁ : 0 ≤ sin x*(dot u (p.vertex i)-dot u (p.vertex j)) := by dsimp only [u]; linarith only [a]
  have h₂ : 0 ≤ sin y*(dot u (p.vertex j)-dot u (p.vertex i)) := by dsimp only [u]; linarith only [b]
  have tangent := le_antisymm (sub_nonneg.mp (nonneg_of_mul_nonneg_right h₂ pos'))
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right h₁ pos))
  apply ij (he.1 (Prod.ext ?_ ?_))
  · dsimp [dot,u,perpendicular,direction] at tie tangent
    linear_combination cos θ*tie - sin θ*tangent -
      ((p.vertex i).1-(p.vertex j).1)*(cos_sq_add_sin_sq θ)
  · dsimp [dot,u,perpendicular,direction] at tie tangent
    linear_combination sin θ*tie + cos θ*tangent -
      ((p.vertex i).2-(p.vertex j).2)*(cos_sq_add_sin_sq θ)

theorem cut_interval_omitting {p : Polygon} (he : IsShortestVertexVisit p)
    (B : Finset (Fin (p.n+1))) {l r b : ℝ} (lt : l<r) (_proper : r-l<2*π)
    (arc : normalsOn p B=angularInterval l r) (omitted : b∉normalsOn p B) :
    ∃ L R, b-2*π<L ∧ L<R ∧ R<b ∧
      ∀ θ ∈ Ioo (b-2*π) b, ∀ j, SupportsAt p j θ →
        (j∈B → θ∈Icc L R) ∧ (θ∈Ioo L R → j∈B) := by
  obtain ⟨n,hn⟩ := reduce_to_turn l b
  let L := l+(n:ℝ)*(2*π)
  let R := r+(n:ℝ)*(2*π)
  have lb : b-2*π<L := by dsimp [L]; linarith [hn.2]
  have lr : L<R := by dsimp [L,R]; linarith
  have rb : R<b := by
    by_contra! h
    apply omitted; rw [arc]
    exact ⟨n,by linarith [hn.1],h⟩
  have inner : Ioo L R ⊆ normalsOn p B := by
    intro x hx; rw [arc]; exact ⟨n,hx.1.le,hx.2.le⟩
  refine ⟨L,R,lb,lr,rb,fun θ ht j hj => ⟨?_,fun h => interior_support_index he B inner h hj⟩⟩
  intro jm
  obtain ⟨m,h₁,h₂⟩ := (show θ∈angularInterval l r from arc ▸ (show θ∈normalsOn p B from ⟨j,jm,hj⟩))
  rcases lt_trichotomy m n with h|e|h
  · have d : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
    have := mul_le_mul_of_nonneg_right d (show 0 ≤ 2*π by positivity)
    dsimp [R] at rb; exfalso; linarith [ht.1]
  · subst m; exact ⟨h₁,h₂⟩
  · have d : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
    have := mul_le_mul_of_nonneg_right d (show 0 ≤ 2*π by positivity)
    dsimp [L] at lb; exfalso; linarith [ht.2]

def bottomAngle : ℝ := 3*π/2

theorem bottom_direction : direction bottomAngle=(0,-1) := by
  rw [show bottomAngle=π+π/2 by unfold bottomAngle; ring]
  simp [direction,cos_add,sin_add]

theorem frame_bottom {p : Polygon} {α : ℝ} (F : SweepFrame α p) :
    SupportsAt p (F.index .p) bottomAngle ∧ SupportsAt p (F.index .q) bottomAngle ∧
      ∀ i, SupportsAt p i bottomAngle → i=F.index .p ∨ i=F.index .q := by
  have a : SupportsAt p (F.index .p) bottomAngle := by
    intro j; rw [bottom_direction,F.left_base]; simpa [dot] using F.above_base j
  have b : SupportsAt p (F.index .q) bottomAngle := by
    intro j; rw [bottom_direction,F.right_base]; simpa [dot] using F.above_base j
  have ne : F.index .p ≠ F.index .q := by
    intro h; have eq := F.left_base; rw [h,F.right_base] at eq
    exact F.width_pos.ne' (congrArg Prod.fst eq)
  exact ⟨a,b,fun _ => support_pair_only F.shortest ne a b⟩

theorem cut_interval_at_bottom {p : Polygon} {α : ℝ} (F : SweepFrame α p)
    (B : Finset (Fin (p.n+1))) {l r : ℝ} (lt : l<r) (proper : r-l<2*π)
    (arc : normalsOn p B=angularInterval l r) (pin : F.index .p∈B) (qout : F.index .q∉B) :
    ∃ L, bottomAngle-2*π<L ∧ L<bottomAngle ∧
      ∀ θ ∈ Ioo (bottomAngle-2*π) bottomAngle, ∀ j, SupportsAt p j θ →
        (j∈B → L ≤ θ) ∧ (L<θ → j∈B) := by
  obtain ⟨bp,bq,only⟩ := frame_bottom F
  have bas : bottomAngle∈angularInterval l r := arc ▸ (show bottomAngle∈normalsOn p B from ⟨_,pin,bp⟩)
  obtain ⟨n,hn,hr⟩ := bas
  let L := l+(n:ℝ)*(2*π)
  let R := r+(n:ℝ)*(2*π)
  have endpt : R=bottomAngle := by
    apply le_antisymm _ hr
    by_contra! h
    let w := min (R-bottomAngle) π
    have pos : 0<w := lt_min (sub_pos.mpr h) pi_pos
    obtain ⟨i,hi,si,x,hx,sx⟩ := one_sided_label p B (b:=bottomAngle) (e:=1) pos (by
      intro x hx; rw [arc]; refine ⟨n,?_,?_⟩
      · linarith [hx.1]
      · have bound : w ≤ R-bottomAngle := min_le_left _ _
        change bottomAngle+1*x ≤ R; linarith [hx.2])
    have eq := (only i si).resolve_right (fun iq => qout (iq ▸ hi))
    rw [eq] at sx
    have z := sx (F.index .q)
    rw [direction_add_basis,direction_add_basis,bottom_direction,F.left_base,F.right_base] at z
    simp [dot,perpendicular] at z
    exact (mul_pos (sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_le (min_le_right _ _))) F.width_pos).not_ge z
  have lb : bottomAngle-2*π<L := by rw [← endpt]; dsimp [L,R]; linarith
  have ub : L<bottomAngle := by rw [← endpt]; dsimp [L,R]; linarith
  have inner : Ioo L bottomAngle ⊆ normalsOn p B := by
    intro x hx; rw [arc]; exact ⟨n,hx.1.le,hx.2.le.trans endpt.ge⟩
  refine ⟨L,lb,ub,fun θ ht j hj => ⟨?_,fun h => interior_support_index F.shortest B inner ⟨h,ht.2⟩ hj⟩⟩
  intro hin
  obtain ⟨m,h₁,h₂⟩ := (show θ∈angularInterval l r from arc ▸ (show θ∈normalsOn p B from ⟨j,hin,hj⟩))
  by_cases h : n ≤ m
  · have d := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ m by exact_mod_cast h) (show 0 ≤ 2*π by positivity)
    dsimp [L]; linarith
  · have d := mul_le_mul_of_nonneg_right (show (m:ℝ)+1 ≤ n by exact_mod_cast (show m+1 ≤ n by omega))
      (show 0 ≤ 2*π by positivity)
    dsimp [R] at endpt; exfalso; linarith [ht.1]

end CurvedProof
end

section
namespace CurvedProof.Curved
open Real Set
open scoped Classical

def leftIndex {α : ℝ} {p : Polygon} (F : SweepFrame α p) (θ : ℝ) : Fin (p.n+1) :=
  if θ=middleAtom α then F.index .bl else if θ=leftAtom α then F.index .a
  else if h : θ∈Icc (π/2) (3*π/2) then (F.left_semicircle θ h).choose else F.index .top

def rightIndex {α : ℝ} {p : Polygon} (F : SweepFrame α p) (θ : ℝ) : Fin (p.n+1) :=
  if θ=middleAtom α then F.index .br else if θ=leftAtom α then F.index .d
  else if h : π-θ∈Icc (-π/2) (π/2) then (F.right_semicircle (π-θ) h).choose else F.index .top

theorem side_indices {α : ℝ} {p : Polygon} (F : SweepFrame α p) {θ : ℝ} (ht : θ∈Icc (π/2) (3*π/2)) :
    (leftIndex F θ ≤ F.index .top ∧ SupportsAt p (leftIndex F θ) θ) ∧
    (F.index .top ≤ rightIndex F θ ∧ SupportsAt p (rightIndex F θ) (π-θ)) := by
  have other : π-θ∈Icc (-π/2) (π/2) := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  by_cases m : θ=middleAtom α
  · subst θ
    simp only [leftIndex,rightIndex,ite_true]
    rw [show π-middleAtom α=2*α-π/2 by unfold middleAtom; ring]
    exact ⟨⟨F.left_before.2.2,F.support_bl⟩,F.right_after.1,F.support_br⟩
  by_cases a : θ=leftAtom α
  · subst θ
    simp only [leftIndex,rightIndex,m,ite_false,ite_true]
    rw [show π-leftAtom α=π/2-α by unfold leftAtom; ring]
    exact ⟨⟨F.left_before.2.1,F.support_a⟩,F.right_after.2.1,F.support_d⟩
  simpa [leftIndex,rightIndex,m,a,ht,other] using
    And.intro (F.left_semicircle θ ht).choose_spec (F.right_semicircle (π-θ) other).choose_spec

def reflectForce : Point →+ Point where
  toFun := mirror
  map_zero' := by ext <;> simp [mirror]
  map_add' a b := by ext <;> simp [mirror,add_comm]

theorem reflect_norm (v : Point) : euclideanNorm (reflectForce v)=euclideanNorm v := by
  simp [reflectForce,mirror,euclideanNorm]

theorem z0_reflect (c s : ℝ) : reflectForce (z0 c s)=z0 c s := by ext <;> simp [reflectForce,mirror,z0]

def cutForce {α : ℝ} {p : Polygon} (F : SweepFrame α p) (n : ℕ) (B : Finset (Fin (p.n+1))) : Point :=
  let z := z0 (cos α) (sin α)
  let v := leftPackets α n
  (if F.index .p∈B then z else 0)+(if F.index .q∈B then z else 0)+
    picked v (fun a => leftIndex F a.angle∈B)+reflectForce (picked v (fun a => rightIndex F a.angle∈B))

theorem packet_balance {α : ℝ} (ha : ValidAngle α) (n : ℕ) :
    let z := z0 (cos α) (sin α); let v := totalForce (leftPackets α n)
    z+z+v+reflectForce v=0 := by
  have ey := congrArg Prod.snd (compound_ends ha n).2.2
  change -d0 _ _+(totalForce (leftPackets α n)).2=0 at ey
  ext <;> simp [z0,reflectForce,mirror]
  linarith only [ey]

theorem cut_balance {α : ℝ} (ha : ValidAngle α) {p : Polygon} (F : SweepFrame α p) (n : ℕ) (B : Finset (Fin (p.n+1))) :
    cutForce F n B+cutForce F n Bᶜ=0 := by
  let v := leftPackets α n
  let z := z0 (cos α) (sin α)
  have one (i : Fin (p.n+1)) : (if i∈B then z else 0)+(if i∉B then z else 0)=z := by by_cases h : i∈B <;> simp [h]
  have l := picked_complement v (fun a => leftIndex F a.angle∈B)
  have r := congrArg reflectForce (picked_complement v (fun a => rightIndex F a.angle∈B))
  rw [map_add] at r
  simp only [cutForce,Finset.mem_compl]
  change (_+_+_+_)+(_+_+_+_)=0
  calc
    _ = ((if F.index .p∈B then z else 0)+(if F.index .p∉B then z else 0))+
        ((if F.index .q∈B then z else 0)+(if F.index .q∉B then z else 0))+
        (picked v (fun a => leftIndex F a.angle∈B)+picked v (fun a => leftIndex F a.angle∉B))+
        (reflectForce (picked v (fun a => rightIndex F a.angle∈B))+
         reflectForce (picked v (fun a => rightIndex F a.angle∉B))) := by abel
    _ = 0 := by rw [one,one,l,r]; exact packet_balance ha n

private theorem window_bound {α : ℝ} (ha : ValidAngle α) (n : ℕ) (sort : decreasing (leftPackets α n))
    (f : ForceAtom → Prop) (last : ¬f (atomB α)) {l r : ℝ} (lr : l<r)
    (h : ∀ a∈leftPackets α n, (f a → a.angle∈Icc l r) ∧ (a.angle∈Ioo l r → f a)) :
    euclideanNorm (picked (leftPackets α n) f) ≤ 1 := by
  have srt := (List.pairwise_append.mp sort).1
  obtain ⟨i,j,e⟩ := picked_interval (smallPackets α n) srt f lr (fun a mem => h a (List.mem_append_left _ mem))
  have d := box_difference ha (small_in_box ha n i) (small_in_box ha n j)
  simp only [walkPoint,add_sub_add_left_eq_sub] at d
  simpa [leftPackets,last,e] using d

private theorem threshold_bound {α : ℝ} (ha : ValidAngle α) (n : ℕ) (sort : decreasing (leftPackets α n))
    (f : ForceAtom → Prop) (t : ℝ) (h : ∀ a∈leftPackets α n, (f a → t ≤ a.angle) ∧ (t<a.angle → f a)) :
    euclideanNorm (z0 (cos α) (sin α)+picked (leftPackets α n) f) ≤ 1 := by
  obtain ⟨k,e⟩ := picked_threshold _ sort f t h
  rw [e]; exact packets_in_disk ha n k

theorem calibration_cut_bound {α : ℝ} (ha : ValidAngle α) (hlt : α<alpha80) {p : Polygon}
    (F : SweepFrame α p) (grouped : F.toSevenContacts.grouped) (n k : ℕ) (hk : 0<k) (hk' : k ≤ p.n) :
    euclideanNorm (cutForce F n (prefixIndices p k)) ≤ 1 := by
  let B := prefixIndices p k
  let v := leftPackets α n
  let z := z0 (cos α) (sin α)
  obtain ⟨sort,ranges⟩ := packet_sorted ha hlt n
  have data (a : ForceAtom) (h : a∈v) := side_indices F (show a.angle∈Icc (π/2) (3*π/2) from
    ⟨(ranges a h).1.le,(ranges a h).2.le⟩)
  have chartL (a : ForceAtom) (h : a∈v) : a.angle∈Ioo (bottomAngle-2*π) bottomAngle := by
    obtain ⟨l,r⟩ := ranges a h; unfold bottomAngle; constructor <;> linarith [pi_pos]
  have chartR (a : ForceAtom) (h : a∈v) : π-a.angle∈Ioo (bottomAngle-2*π) bottomAngle := by
    obtain ⟨l,r⟩ := ranges a h; unfold bottomAngle; constructor <;> linarith [pi_pos]
  obtain ⟨l,r,lr,proper,arc⟩ := prefix_normal_arc p F.shortest hk hk'
  have middleL : leftIndex F (atomB α).angle=F.index .bl := by simp [leftIndex,atomB]
  have middleR : rightIndex F (atomB α).angle=F.index .br := by simp [rightIndex,atomB]
  have complement (h : euclideanNorm (cutForce F n Bᶜ) ≤ 1) : euclideanNorm (cutForce F n B) ≤ 1 := by
    have e := eq_neg_of_add_eq_zero_left (cut_balance ha F n B)
    rwa [e,euclideanNorm_neg]
  by_cases pin : F.index .p∈B
  · by_cases qin : F.index .q∈B
    · apply complement
      have leftIn (a : ForceAtom) (h : a∈v) : leftIndex F a.angle∈B :=
        mem_prefix.mpr (lt_of_le_of_lt ((data a h).1.1.trans F.right_after.2.2) (mem_prefix.mp qin))
      have noLeft := picked_empty v (fun a => leftIndex F a.angle∈Bᶜ) (fun a h m => Finset.mem_compl.mp m (leftIn a h))
      have noLast : rightIndex F (atomB α).angle∉Bᶜ := by
        rw [middleR]; exact fun m => Finset.mem_compl.mp m
          (mem_prefix.mpr (lt_of_le_of_lt (grouped.2.trans (min_le_right _ _)) (mem_prefix.mp qin)))
      have omitB : bottomAngle∉normalsOn p Bᶜ := by
        rintro ⟨i,hi,hs⟩; rcases (frame_bottom F).2.2 i hs with e|e <;> subst i
        exacts [Finset.mem_compl.mp hi pin,Finset.mem_compl.mp hi qin]
      have c₁ : B.Nonempty := ⟨_,pin⟩
      have c₂ : Bᶜ.Nonempty := ⟨Fin.last p.n,Finset.mem_compl.mpr (by simp [B,hk'.not_gt])⟩
      obtain ⟨u,hu⟩ := prefix_separating_direction p F.shortest k hk hk'
      obtain ⟨l',r',lr',pr',arc'⟩ := normals_arc_of_separated p Bᶜ c₂ (by simpa using c₁) (-u) (by
        intro i hi j hj
        have ji : j∈B := by simpa using hj
        have s := hu j i (mem_prefix.mp ji) (le_of_not_gt (fun h => Finset.mem_compl.mp hi (mem_prefix.mpr h)))
        simp [dot] at s ⊢; linarith only [s])
      obtain ⟨L,R,_,LT,_,win⟩ := cut_interval_omitting F.shortest Bᶜ lr' pr' arc' omitB
      have rad := window_bound ha n sort (fun a => rightIndex F a.angle∈Bᶜ) noLast
        (show π-R<π-L by linarith) (by
          intro a h
          obtain ⟨f,g⟩ := win _ (chartR a h) _ (data a h).2.2
          constructor
          · intro m; obtain ⟨lo,up⟩ := f m; constructor <;> linarith
          · intro m; apply g; constructor <;> linarith [m.1,m.2])
      have pp : F.index .p∉Bᶜ := fun h => Finset.mem_compl.mp h pin
      have qq : F.index .q∉Bᶜ := fun h => Finset.mem_compl.mp h qin
      simp only [cutForce,show leftPackets α n=v from rfl,noLeft,pp,qq,ite_false,add_zero,zero_add,reflect_norm]
      exact rad
    · obtain ⟨L,_,_,win⟩ := cut_interval_at_bottom F B lr proper arc pin qin
      by_cases side : π/2 ≤ L
      · have noRight := picked_empty v (fun a => rightIndex F a.angle∈B) (by
          intro a h mem
          have low := (win _ (chartR a h) _ (data a h).2.2).1 mem
          linarith [(ranges a h).1])
        have rad := threshold_bound ha n sort (fun a => leftIndex F a.angle∈B) L (fun a h =>
          win _ (chartL a h) _ (data a h).1.2)
        change euclideanNorm (cutForce F n B) ≤ 1
        simp only [cutForce,show leftPackets α n=v from rfl,pin,qin,ite_true,ite_false,add_zero,noRight,map_zero]
        exact rad
      · apply complement
        have noLeft := picked_empty v (fun a => leftIndex F a.angle∈Bᶜ) (by
          intro a h mem
          exact Finset.mem_compl.mp mem ((win _ (chartL a h) _ (data a h).1.2).2
            ((lt_of_not_ge side).trans (ranges a h).1)))
        have rad := threshold_bound ha n sort (fun a => rightIndex F a.angle∈Bᶜ) (π-L) (by
          intro a h
          obtain ⟨f,g⟩ := win _ (chartR a h) _ (data a h).2.2
          constructor
          · intro m; have le := le_of_not_gt (fun x => Finset.mem_compl.mp m (g x)); linarith
          · intro gt; exact Finset.mem_compl.mpr (fun m => (by linarith only [f m,gt] : False)))
        have pp : F.index .p∉Bᶜ := fun h => Finset.mem_compl.mp h pin
        have qq : F.index .q∈Bᶜ := Finset.mem_compl.mpr qin
        simp only [cutForce,show leftPackets α n=v from rfl,noLeft,pp,qq,ite_false,ite_true,zero_add,add_zero]
        rw [← z0_reflect (cos α) (sin α),← map_add,reflect_norm]; exact rad
  · have qout : F.index .q∉B := fun m => pin (mem_prefix.mpr
        (lt_of_le_of_lt (F.left_before.1.trans F.right_after.2.2) (mem_prefix.mp m)))
    have noRight := picked_empty v (fun a => rightIndex F a.angle∈B) (by
      intro a h m
      exact pin (mem_prefix.mpr (lt_of_le_of_lt (F.left_before.1.trans (data a h).2.1) (mem_prefix.mp m))))
    have noLast : leftIndex F (atomB α).angle∉B := by
      rw [middleL]; intro m; exact pin (mem_prefix.mpr (lt_of_le_of_lt
        ((le_max_left _ _).trans grouped.1) (mem_prefix.mp m)))
    have omitB : bottomAngle∉normalsOn p B := by
      rintro ⟨i,hi,hs⟩; rcases (frame_bottom F).2.2 i hs with e|e <;> subst i
      exacts [pin hi,qout hi]
    obtain ⟨L,R,_,LT,_,win⟩ := cut_interval_omitting F.shortest B lr proper arc omitB
    have rad := window_bound ha n sort (fun a => leftIndex F a.angle∈B) noLast LT (fun a h =>
      win _ (chartL a h) _ (data a h).1.2)
    change euclideanNorm (cutForce F n B) ≤ 1
    simp only [cutForce,show leftPackets α n=v from rfl,pin,qout,ite_false,zero_add,noRight,map_zero,add_zero]
    exact rad

end CurvedProof.Curved
end

section
namespace CurvedProof.Curved
open Real Set

def normalValue (p : Polygon) (θ : ℝ) := support p.vertices (direction θ)
def pairedValue (p : Polygon) (θ : ℝ) := normalValue p θ+normalValue p (π-θ)
def packetWork (p : Polygon) (v : List ForceAtom) := (v.map (fun a => a.mass*pairedValue p a.angle)).sum

theorem normalValue_period (p : Polygon) (θ : ℝ) : normalValue p (θ+2*π)=normalValue p θ := by
  simp [normalValue,direction,cos_add_two_pi,sin_add_two_pi]

theorem gauge_by_angles (p : Polygon) (α θ : ℝ) : gauge α p.vertices θ =
    normalValue p (π/2-θ-α)+normalValue p (π/2-θ+α)+2*cos α*normalValue p (3*π/2-θ) := by
  have a : nPlus α=direction (π/2-α) := by simp [nPlus,direction,cos_pi_div_two_sub,sin_pi_div_two_sub]
  have b : nMinus α=direction (π/2+α) := by simp [nMinus,direction,cos_add,sin_add]
  have c : nZero=direction (3*π/2) := by rw [show 3*π/2=π+π/2 by ring]; simp [nZero,direction,cos_add,sin_add]
  simp only [gauge,a,b,c,rotate_direction,normalValue]
  rw [show π/2-α+ -θ=π/2-θ-α by ring,show π/2+α+ -θ=π/2-θ+α by ring,show 3*π/2+ -θ=3*π/2-θ by ring]

theorem arc_pair_reading (p : Polygon) (α ν : ℝ) :
    gauge α p.vertices (3*π/2-ν)+gauge α p.vertices (π/2+ν) =
      pairedValue p (ν+(π-α))+pairedValue p (2*π-ν-α)+2*cos α*pairedValue p ν := by
  simp only [gauge_by_angles,pairedValue]
  rw [show π/2-(3*π/2-ν)-α=ν+(π-α)-2*π by ring,
    show π/2-(3*π/2-ν)+α=π-(2*π-ν-α) by ring,
    show 3*π/2-(3*π/2-ν)=ν by ring,
    show π/2-(π/2+ν)-α=2*π-ν-α-2*π by ring,
    show π/2-(π/2+ν)+α=π-(ν+(π-α)) by ring,
    show 3*π/2-(π/2+ν)=π-ν by ring]
  have per (x : ℝ) : normalValue p (x-2*π)=normalValue p x := by
    simpa using (normalValue_period p (x-2*π)).symm
  rw [per,per]; ring

theorem fixed_reading {α : ℝ} {p : Polygon} (F : SweepFrame α p) :
    let c := cos α; let s := sin α
    A0 c s*gauge α p.vertices 0+A1 c s*(gauge α p.vertices (π-α)+gauge α p.vertices (π+α))=
      w c s*pairedValue p (leftAtom α)+A1 c s*pairedValue p (middleAtom α) := by
  have base : normalValue p (-(π/2))=0 := by
    have n : direction (-(π/2))=nZero := by simp [direction,nZero]
    rw [normalValue,n,support_at_vertex p (F.index .p) _ (by intro j; rw [F.left_base]; simpa [nZero,dot] using F.above_base j),F.left_base]
    simp [nZero,dot]
  have per (x : ℝ) : normalValue p (x-2*π)=normalValue p x := by simpa using (normalValue_period p (x-2*π)).symm
  have base' : normalValue p (3*π/2)=0 := by rwa [show 3*π/2= -(π/2)+2*π by ring,normalValue_period]
  dsimp only
  simp only [gauge_by_angles,pairedValue,sub_zero]
  rw [show π/2-α=π-leftAtom α by unfold leftAtom; ring,
    show π/2+α=leftAtom α by rfl,base',
    show π/2-(π-α)-α= -(π/2) by ring,base,
    show π/2-(π-α)+α=π-middleAtom α by unfold middleAtom; ring,
    show 3*π/2-(π-α)=leftAtom α by unfold leftAtom; ring,
    show π/2-(π+α)-α=middleAtom α-2*π by unfold middleAtom; ring,per,
    show π/2-(π+α)+α= -(π/2) by ring,base,
    show 3*π/2-(π+α)=π-leftAtom α by unfold leftAtom; ring]
  unfold w; ring

@[simp] theorem packetWork_append (p : Polygon) (a b : List ForceAtom) : packetWork p (a++b)=packetWork p a+packetWork p b := by simp [packetWork]

private theorem range_sum {M : Type} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ((List.range N).map f).sum=∑ i : Fin N, f i := by
  induction N with
  | zero => simp
  | succ n ih => simp [List.range_succ,Fin.sum_univ_castSucc,ih]

theorem packet_reading_sum (p : Polygon) (α q d : ℝ) (n : ℕ) :
    packetWork p (packet α q d n)=
      ∑ i : Fin (n+1), d*(2*sin (meshStep α n/2))*pairedValue p (q-((i:ℝ)+1/2)*meshStep α n) := by
  simp only [packetWork,packet,arcCells,List.map_map]
  exact range_sum _ _

theorem packetWork_eq_mesh {p : Polygon} {α : ℝ} (F : SweepFrame α p) (ha : ValidAngle α) (n : ℕ) :
    packetWork p (leftPackets α n)=meshReading α p n := by
  let h := meshStep α n
  let K := meshWeight α n
  have wid := packet_width α n
  have hc := (sin_cos_pos (valid_angle_bounds ha).2.2).2.ne'
  have step : meshStep α n/2=arcAngle (cos α) (sin α)/(2*((n:ℝ)+1)) := by dsimp [meshStep]; field_simp
  have ww : sideScale α*(2*sin (meshStep α n/2))=K := by rw [step]; dsimp [sideScale,K,meshWeight]; ring
  have mm : 1*(2*sin (meshStep α n/2))=K*(2*cos α) := by rw [step]; dsimp [K,meshWeight]; field_simp [hc]
  have revMid (i : Fin (n+1)) : mainHigh α-((i:ℝ)+1/2)*h=meshMid α n i.rev := by
    have le : i.val ≤ n := by omega
    have ri : (i.rev.val:ℝ)=(n:ℝ)-i.val := by
      rw [Fin.val_rev,show n+1-(i.val+1)=n-i.val by omega,Nat.cast_sub le]
    unfold meshMid; rw [ri]
    change mainHigh α-((i:ℝ)+1/2)*h=mainLow α+((n:ℝ)-i+1/2)*arcAngle _ _/_
    rw [show ∀ x : ℝ, x*arcAngle (cos α) (sin α)/((n:ℝ)+1)=x*h by intro x; dsimp [h,meshStep]; ring]
    unfold mainHigh
    change ((n:ℝ)+1)*h=_ at wid
    linarith only [wid]
  have rightMid (i : Fin (n+1)) : upperHigh α-((i:ℝ)+1/2)*h=2*π-meshMid α n i-α := by
    dsimp [upperHigh,meshMid,mainLow,h,meshStep]; ring
  have revSum (f : Fin (n+1) → ℝ) : (∑ i : Fin (n+1), f i.rev)=∑ i, f i :=
    Equiv.sum_comp Fin.revPerm f
  have pblock : packetWork p (packetP α n)=∑ i : Fin (n+1), K*pairedValue p (meshMid α n i+(π-α)) := by
    rw [packetP,packet_reading_sum,← revSum (fun i => K*pairedValue p (meshMid α n i+(π-α)))]
    apply Finset.sum_congr rfl; intro i _
    rw [ww,← revMid]
    congr 2; unfold leftHigh; change _-_*h=_; ring
  have mblock : packetWork p (packetM α n)=∑ i : Fin (n+1), K*(2*cos α)*pairedValue p (meshMid α n i) := by
    rw [packetM,packet_reading_sum,← revSum (fun i => K*(2*cos α)*pairedValue p (meshMid α n i))]
    apply Finset.sum_congr rfl; intro i _
    rw [mm,← revMid]
  have tblock : packetWork p (packetT α n)=∑ i : Fin (n+1), K*pairedValue p (2*π-meshMid α n i-α) := by
    rw [packetT,packet_reading_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [ww]; exact congrArg (fun θ => K*pairedValue p θ) (rightMid i)
  unfold leftPackets smallPackets risingPackets
  simp only [packetWork_append,pblock,mblock,tblock,meshReading]
  rw [fixed_reading F]
  simp only [arc_pair_reading,mul_add,Finset.sum_add_distrib]
  have singleton (a : ForceAtom) : packetWork p [a]=a.mass*pairedValue p a.angle := by simp [packetWork]
  rw [singleton,singleton]
  dsimp only [atomA,atomB]
  dsimp only [K]
  simp only [← mul_assoc]
  abel

end CurvedProof.Curved
end

section
namespace CurvedProof.Curved
open Real Set
open scoped Classical

private theorem list_index_sum {A M : Type} [AddCommMonoid M] (v : List A) (f : A → M) :
    (∑ i : Fin v.length, f (v.get i))=(v.map f).sum := by
  rw [← List.sum_ofFn]
  have eq : List.ofFn (fun i : Fin v.length => v.get i)=v := List.ofFn_getElem
  simpa only [List.map_ofFn,Function.comp_def] using congrArg (fun w : List A => (w.map f).sum) eq

def doubledLabels {α : ℝ} {p : Polygon} (F : SweepFrame α p) (v : List ForceAtom) :
    List (Fin (p.n+1) × Point) :=
  v.flatMap (fun a => [(leftIndex F a.angle,a.force),(rightIndex F a.angle,reflectForce a.force)])

private theorem doubled_sum {α : ℝ} {p : Polygon} (F : SweepFrame α p) (v : List ForceAtom) :
    ((doubledLabels F v).map Prod.snd).sum=totalForce v+reflectForce (totalForce v) := by
  induction v with
  | nil => simp [doubledLabels]
  | cons a v ih =>
    change a.force+(reflectForce a.force+((doubledLabels F v).map Prod.snd).sum)=_
    rw [ih,force_cons,map_add]; abel

private theorem doubled_cut {α : ℝ} {p : Polygon} (F : SweepFrame α p) (v : List ForceAtom) (B : Finset (Fin (p.n+1))) :
    ((doubledLabels F v).map (fun x => if x.1∈B then x.2 else 0)).sum=
    picked v (fun a => leftIndex F a.angle∈B)+reflectForce (picked v (fun a => rightIndex F a.angle∈B)) := by
  induction v with
  | nil => simp [doubledLabels]
  | cons a v ih =>
    change (if leftIndex F a.angle∈B then a.force else 0)+((if rightIndex F a.angle∈B then reflectForce a.force else 0)+((doubledLabels F v).map (fun x => if x.1∈B then x.2 else 0)).sum)=_
    rw [ih,picked_cons,picked_cons,map_add]
    by_cases l : leftIndex F a.angle∈B <;> by_cases r : rightIndex F a.angle∈B <;> simp [l,r] <;> abel

private theorem one_pair {α : ℝ} {p : Polygon} (F : SweepFrame α p) (a : ForceAtom) (ha : a.angle∈Icc (π/2) (3*π/2)) :
    dot a.force (p.vertex (leftIndex F a.angle))+dot (reflectForce a.force) (p.vertex (rightIndex F a.angle))=
      a.mass*pairedValue p a.angle := by
  obtain ⟨⟨_,l⟩,_,r⟩ := side_indices F ha
  rw [pairedValue,normalValue,normalValue,support_at_vertex p _ _ l,support_at_vertex p _ _ r]
  simp [ForceAtom.force,reflectForce,mirror,dot,direction,cos_pi_sub,sin_pi_sub]
  ring

private theorem doubled_work {α : ℝ} {p : Polygon} (F : SweepFrame α p) (v : List ForceAtom)
    (range : ∀ a∈v, a.angle∈Icc (π/2) (3*π/2)) :
    ((doubledLabels F v).map (fun x => dot x.2 (p.vertex x.1))).sum=packetWork p v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change dot a.force _+(dot (reflectForce a.force) _+((doubledLabels F v).map _).sum)=_
    rw [← add_assoc,one_pair F a (range _ (by simp)),ih (fun b h => range _ (List.mem_cons_of_mem _ h))]
    rfl

theorem meshReading_le_length {α : ℝ} (ha : ValidAngle α) (hlt : α<alpha80) (p : Polygon)
    (F : SweepFrame α p) (hg : F.toSevenContacts.grouped) (n : ℕ) : meshReading α p n ≤ p.length := by
  let v := leftPackets α n
  let z := z0 (cos α) (sin α)
  let labels : List (Fin (p.n+1) × Point) := (F.index .p,z)::(F.index .q,z)::doubledLabels F v
  let idx (j : Fin labels.length) := (labels.get j).1
  let q (j : Fin labels.length) := (labels.get j).2
  have total : ∑ j, q j=0 := by
    rw [show (∑ j, q j)=(labels.map Prod.snd).sum from list_index_sum labels Prod.snd]
    change z+(z+((doubledLabels F v).map Prod.snd).sum)=0
    rw [doubled_sum]
    simpa only [add_assoc] using packet_balance ha n
  have cut (k : ℕ) (hk : k<p.n) : euclideanNorm (∑ j, if (idx j).val ≤ k then q j else 0) ≤ 1 := by
    let B := prefixIndices p (k+1)
    let f (x : Fin (p.n+1) × Point) := if x.1∈B then x.2 else 0
    have e : ∀ j, (if (idx j).val ≤ k then q j else 0)=f (labels.get j) := by
      intro j; simp [f,B,idx,q]
    simp only [e,list_index_sum]
    change euclideanNorm ((if F.index .p∈B then z else 0)+((if F.index .q∈B then z else 0)+
      ((doubledLabels F v).map (fun x => if x.1∈B then x.2 else 0)).sum)) ≤ 1
    rw [doubled_cut]
    simpa only [cutForce,add_assoc] using calibration_cut_bound ha hlt F hg n (k+1) (by omega) (by omega)
  have work := labeled_projection_bound p idx q 1 total cut
  have e : (∑ j, dot (q j) (p.vertex (idx j)))=
      (labels.map (fun x => dot x.2 (p.vertex x.1))).sum := list_index_sum labels (fun x => dot x.2 (p.vertex x.1))
  rw [e,one_mul] at work
  change dot z (p.vertex (F.index .p))+(dot z (p.vertex (F.index .q))+
    ((doubledLabels F v).map (fun x => dot x.2 (p.vertex x.1))).sum) ≤ p.length at work
  rw [doubled_work F v (fun a h => ⟨((packet_sorted ha hlt n).2 a h).1.le,((packet_sorted ha hlt n).2 a h).2.le⟩),
    F.left_base,F.right_base] at work
  simpa [z,z0,dot,v,packetWork_eq_mesh F ha n] using work

theorem ordinary_order {α : ℝ} (ha : ValidAngle α) : OrdinaryOrderAt α := by
  intro p F hg
  rcases lt_or_eq_of_le ha.2 with h|h
  · exact ordinary_of_mesh ha p (meshReading_le_length ha h p F hg)
  · subst α
    obtain ⟨θ,hθ⟩ := eighty_seven_contacts F.toSevenContacts
    obtain ⟨_,_,hw,_,hs,_⟩ := weight_and_length ha
    have hprod := mul_le_mul_of_nonneg_right hs p.length_nonneg
    exact ⟨θ,by nlinarith only [hprod,mul_le_mul_of_nonneg_left hθ hw.le]⟩

end CurvedProof.Curved
end

section
namespace CurvedProof.Curved
open Real Set CurvedProof.Algebra

theorem curved_endpoint_theorem {α : ℝ} (ha : ValidAngle α) :
    Escapes α (path α ha) ∧ (path α ha).length=candidateLength α ∧
    IsLeast (escapeSpectrum α) (candidateLength α) ∧ escapeLength α=candidateLength α :=
  exact_from_sweep_and_ordinary ha
    (standard_position ⟨(valid_angle_bounds ha).2.2.1.le,(valid_angle_bounds ha).2.2.2.le⟩) (ordinary_order ha)

theorem escape_length_formula {α : ℝ} (ha : α∈Icc alphaStar alpha80) :
    escapeLength α = 2*V (cos α)-8*(sin α)^2*cos α*(1-cos α)/V (cos α)+
      4*sin α*arctan (tangentRatio (cos α) (sin α)) :=
  (curved_endpoint_theorem ha).2.2.2.trans (length_expanded ha)

end CurvedProof.Curved
end

section
namespace CurvedProof.Curved
open Real Set

def circleAt (α φ : ℝ) := center (cos α) (sin α)+radius (cos α) (sin α) • direction φ

def Maximizes {α : ℝ} (ha : ValidAngle α) (ν : ℝ) (x : Point) : Prop :=
  Seen α ha x ∧ ∀ y, Seen α ha y → dot (direction ν) y ≤ dot (direction ν) x

theorem circle_arm {α x : ℝ} (ha : ValidAngle α) (hx : x∈Icc 0 1) :
    arm (cos α) (sin α) (1+x)=circleAt α (mainHigh α-arcAngle (cos α) (sin α)*x) := by
  rw [arm_middle ha hx,normal_arc,normal_angle]
  unfold circleAt; congr 3; unfold coreLeft mainHigh mainLow; ring

theorem seen_circle {α ν : ℝ} (ha : ValidAngle α) (h : ν∈Icc (mainLow α) (mainHigh α)) :
    Seen α ha (circleAt α ν) := by
  let δ := arcAngle (cos α) (sin α)
  have wid : mainHigh α-mainLow α=δ := by unfold mainHigh; ring
  rcases eq_or_lt_of_le (positive_parameters ha).2.2.1 with zero|pos
  · have eq : ν=mainHigh α := by change 0=δ at zero; linarith [h.1,h.2]
    have e := circle_arm ha (x:=0) ⟨le_rfl,by norm_num⟩
    simp only [mul_zero,sub_zero,add_zero] at e
    rw [eq,← e]; exact arm_seen ha (by constructor <;> norm_num)
  · change 0<δ at pos
    let x := (mainHigh α-ν)/δ
    have hx : x∈Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr h.2) pos.le,(div_le_one pos).mpr (by linarith [h.1])⟩
    have eq : mainHigh α-δ*x=ν := by dsimp [x]; field_simp; ring
    have e := circle_arm ha hx
    change _=circleAt α (mainHigh α-δ*x) at e
    rw [eq] at e; rw [← e]; exact arm_seen ha ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem circle_junctions {α : ℝ} (ha : ValidAngle α) :
    let c := cos α; let s := sin α; let ℓ := straight c s
    P+ℓ • direction (mainHigh α-π/2)=circleAt α (mainHigh α) ∧
    T c s-ℓ • direction (mainLow α-π/2)=circleAt α (mainLow α) := by
  obtain ⟨_,_,p,t⟩ := tangent_junctions ha
  have ht : uT (cos α) (sin α)=direction (mainLow α-π/2) := by rw [tangent_direction]; congr 1; unfold mainLow; ring
  have hp : uP (cos α) (sin α)=direction (mainHigh α-π/2) := by
    rw [uP,tangent_direction,rotate_direction]; congr 1; unfold mainHigh mainLow; ring
  have J (v : ℝ) : Jturn (direction (v-π/2))=direction v := by ext <;> simp [Jturn,direction,cos_sub_pi_div_two,sin_sub_pi_div_two]
  simpa only [circleAt,hp,ht,J] using And.intro p t

theorem arm_projection_bound {α : ℝ} (ha : ValidAngle α) (u : Point) (M : ℝ)
    (p : dot u P ≤ M) (t : dot u (T (cos α) (sin α)) ≤ M)
    (circle : ∀ ν∈Icc (mainLow α) (mainHigh α),dot u (circleAt α ν) ≤ M) :
    ∀ x∈Icc (0:ℝ) 3, dot u (arm (cos α) (sin α) x) ≤ M := by
  let c := cos α; let s := sin α; let δ := arcAngle c s
  have pos : 0 ≤ δ := (positive_parameters ha).2.2.1
  have wid : mainHigh α-mainLow α=δ := by dsimp [mainHigh,δ,c,s]; ring
  have mid (x : ℝ) (hx : x∈Icc 0 1) : dot u (arm c s (1+x)) ≤ M := by
    rw [circle_arm ha hx]
    apply circle
    change mainLow α ≤ mainHigh α-δ*x ∧ mainHigh α-δ*x ≤ mainHigh α
    constructor <;> linarith only [wid,mul_nonneg pos hx.1,mul_le_mul_of_nonneg_left hx.2 pos]
  have at1 : dot u (arm c s 1) ≤ M := by simpa using mid 0 (by constructor <;> norm_num)
  have at2 : dot u (arm c s 2) ≤ M := by convert mid 1 (by constructor <;> norm_num) using 1; norm_num
  have between (A v : Point) (x : ℝ) (hx : x∈Icc 0 1) (hA : dot u A ≤ M) (hB : dot u (A+v) ≤ M) :
      dot u (A+x • v) ≤ M := by
    have e : dot u (A+x • v)=(1-x)*dot u A+x*dot u (A+v) := by simp [dot]; ring
    rw [e]; linarith only [mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hx.2),mul_le_mul_of_nonneg_left hB hx.1]
  intro x hx
  by_cases h : x ≤ 1
  · rw [arm_first c s ⟨hx.1,h⟩,mul_comm (straight c s) x,← smul_smul]
    apply between _ _ _ ⟨hx.1,h⟩ p
    simpa only [arm_first c s (show (1:ℝ)∈Icc 0 1 from ⟨by norm_num,le_rfl⟩),mul_one] using at1
  by_cases h' : x ≤ 2
  · have e := mid (x-1) ⟨by linarith,by linarith⟩
    simpa only [show 1+(x-1)=x by ring] using e
  · let y := x-2
    have hy : y∈Icc 0 1 := ⟨by dsimp [y]; linarith,by dsimp [y]; linarith [hx.2]⟩
    rw [show x=2+y by dsimp [y]; ring,arm_last c s hy,mul_comm (straight c s) y,← smul_smul]
    apply between _ _ _ hy at2
    have e := arm_last c s (x:=1) (by constructor <;> norm_num)
    norm_num at e
    rw [← e,arm_end ha le_rfl]; exact t

private theorem sees_either {α : ℝ} (ha : ValidAngle α) {x : Point} (hx : Seen α ha x) :
    ∃ v∈Icc (0:ℝ) 3, x=arm (cos α) (sin α) v ∨ x=mirror (arm (cos α) (sin α) v) := by
  let c := cos α; let s := sin α
  have nonzero : 2*c≠0 := (mul_pos (by norm_num) (sin_cos_pos (valid_angle_bounds ha).2.2).2).ne'
  have cancel {a b : Point} (e : (2*c) • a=(2*c) • b) : a=b := by
    simpa only [smul_smul,inv_mul_cancel₀ nonzero,one_smul] using congrArg (fun z : Point => (2*c)⁻¹ • z) e
  obtain ⟨t,ht⟩ := hx
  change walk c s (t:ℝ)=(2*c) • x at ht
  by_cases h : (t:ℝ) ≤ 1/2
  · let v := 6*(t:ℝ)
    have hv : v∈Icc 0 3 := ⟨by dsimp [v]; linarith [t.2.1],by dsimp [v]; linarith⟩
    have e := walk_left ha hv.2
    rw [show v/6=(t:ℝ) by dsimp [v]; ring] at e
    exact ⟨v,hv,Or.inl (cancel (ht.symm.trans e))⟩
  · let v := 6*(1-(t:ℝ))
    have hv : v∈Icc 0 3 := ⟨by dsimp [v]; linarith [t.2.2],by dsimp [v]; linarith⟩
    have e := walk_right ha hv.2
    rw [show (6-v)/6=(t:ℝ) by dsimp [v]; ring] at e
    exact ⟨v,hv,Or.inr (cancel (ht.symm.trans e))⟩

theorem maximizes_of_left {α ν : ℝ} (ha : ValidAngle α) (hn : ν∈Icc (π/2) (3*π/2)) {x : Point}
    (hx : Seen α ha x) (bound : ∀ v∈Icc (0:ℝ) 3,
      dot (direction ν) (arm (cos α) (sin α) v) ≤ dot (direction ν) x) : Maximizes ha ν x := by
  refine ⟨hx,fun y hy => ?_⟩
  obtain ⟨v,hv,e|e⟩ := sees_either ha hy
  · rw [e]; exact bound v hv
  · rw [e]; apply le_trans _ (bound v hv)
    have cn := cos_nonpos_of_pi_div_two_le_of_le hn.1 (by linarith [hn.2] : ν ≤ π+π/2)
    have xn := arm_left_of_axis ha hv.2
    simp [dot,mirror,direction]
    linarith only [mul_nonneg_of_nonpos_of_nonpos cn xn]

theorem maximizes_mirror {α ν : ℝ} {ha : ValidAngle α} {x : Point} (h : Maximizes ha ν x) : Maximizes ha (π-ν) (mirror x) := by
  have eq (a : Point) : dot (direction (π-ν)) a=dot (direction ν) (mirror a) := by simp [dot,mirror,direction,cos_pi_sub,sin_pi_sub]
  refine ⟨mirror_seen ha h.1,fun y hy => ?_⟩
  rw [eq,eq,show mirror (mirror x)=x by ext <;> simp [mirror]]
  exact h.2 _ (mirror_seen ha hy)

end CurvedProof.Curved
end

section
namespace CurvedProof.Curved
open Real Set

private theorem tangent_projection (ν b : ℝ) :
    dot (direction ν) (direction (b-π/2))=sin (b-ν) := by
  simp [dot,direction,cos_sub_pi_div_two,sin_sub]; ring

theorem circle_projection (α ν φ : ℝ) : dot (direction ν) (circleAt α φ)=
    dot (direction ν) (center (cos α) (sin α))+radius (cos α) (sin α)*cos (ν-φ) := by
  simp [dot,circleAt,direction,cos_sub]; ring

private theorem half_table {α ν : ℝ} (ha : ValidAngle α) (hn : ν∈Icc (π/2) (3*π/2)) :
    (mainHigh α ≤ ν → Maximizes ha ν P) ∧
    (ν∈Icc (mainLow α) (mainHigh α) → Maximizes ha ν (circleAt α ν)) ∧
    (ν ≤ mainLow α → Maximizes ha ν (T (cos α) (sin α))) := by
  let c := cos α; let s := sin α; let ℓ := straight c s
  let l := mainLow α; let h := mainHigh α
  let D (x : Point) := dot (direction ν) x
  obtain ⟨_,_,_,lt,lh,hu,up,_,_,_⟩ := packet_order ha
  have lh' : l ≤ h := lh
  have lmin : π/2<l := by
    obtain ⟨m,mt,t,_,_⟩ := packet_order ha; dsimp [l]; linarith
  have hmax : h<π := hu.trans up
  have nonneg : 0 ≤ ℓ := (positive_parameters ha).1.le
  have rad : 0 ≤ radius c s := by obtain ⟨hs,hc⟩ := sin_cos_pos (valid_angle_bounds ha).2.2; dsimp [radius,c,s]; positivity
  obtain ⟨hp,ht⟩ := circle_junctions ha
  have du (k : ℝ) (v : Point) : dot (direction ν) (k • v)=k*dot (direction ν) v := by simp [dot]; ring
  have pEq : D P+ℓ*sin (h-ν)=D (circleAt α h) := by
    change _=dot _ (circleAt α (mainHigh α))
    rw [← hp,dot_add,du,tangent_projection]
  have tEq : D (T c s)-ℓ*sin (l-ν)=D (circleAt α l) := by
    change _=dot _ (circleAt α (mainLow α))
    have ds (a b : Point) : dot (direction ν) (a-b)=dot (direction ν) a-dot (direction ν) b := by simp [dot]; ring
    rw [← ht,ds,du,tangent_projection]
  have sinUp {x : ℝ} (xl : l ≤ x) (xh : x ≤ h) (le : ν ≤ x) : 0 ≤ ℓ*sin (x-ν) :=
    mul_nonneg nonneg (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr le) (by linarith [hn.1,pi_pos]))
  have sinDown {x : ℝ} (xl : l ≤ x) (xh : x ≤ h) (le : x ≤ ν) : ℓ*sin (x-ν) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos nonneg (sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr le) (by linarith [hn.2]))
  have compare (a b : ℝ) (co : cos (ν-a) ≤ cos (ν-b)) : D (circleAt α a) ≤ D (circleAt α b) := by
    dsimp only [D]; rw [circle_projection,circle_projection]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left co rad)
  have fill {x : Point} (seen : Seen α ha x) (p : D P ≤ D x) (t : D (T c s) ≤ D x)
      (arc : ∀ φ∈Icc l h, D (circleAt α φ) ≤ D x) : Maximizes ha ν x :=
    maximizes_of_left ha hn seen (arm_projection_bound ha _ _ p t arc)
  have incl : l∈Icc l h := ⟨le_rfl,lh'⟩
  have inch : h∈Icc l h := ⟨lh',le_rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro high
    change h ≤ ν at high
    have cp : D (circleAt α h) ≤ D P := by linarith only [pEq,sinDown inch.1 inch.2 high]
    have arc (x : ℝ) (hx : x∈Icc l h) : D (circleAt α x) ≤ D (circleAt α h) := compare _ _
      (cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ ν-h) (by linarith [hn.2,hx.1] : ν-x ≤ π) (by linarith [hx.2]))
    exact fill (seen_vertices ha).1 le_rfl
      (by linarith only [tEq,sinDown incl.1 incl.2 (lh'.trans high),arc l incl,cp]) (fun x hx => (arc _ hx).trans cp)
  · intro mid
    change ν∈Icc l h at mid
    have arc (x : ℝ) : D (circleAt α x) ≤ D (circleAt α ν) := compare _ _ (by simpa using cos_le_one (ν-x))
    exact fill (seen_circle ha mid) (by linarith only [pEq,sinUp inch.1 inch.2 mid.2,arc h])
      (by linarith only [tEq,sinDown incl.1 incl.2 mid.1,arc l]) (fun x _ => arc x)
  · intro low
    change ν ≤ l at low
    have ct : D (circleAt α l) ≤ D (T c s) := by linarith only [tEq,sinUp incl.1 incl.2 low]
    have arc (x : ℝ) (hx : x∈Icc l h) : D (circleAt α x) ≤ D (circleAt α l) := by
      apply compare
      have flip (z : ℝ) : cos (ν-z)=cos (z-ν) := by rw [← cos_neg (ν-z),neg_sub]
      rw [flip,flip]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hn.1,hx.2,pi_pos]) (by linarith [hx.1])
    exact fill (seen_vertices ha).2.2
      (by linarith only [pEq,sinUp inch.1 inch.2 (low.trans lh'),arc h inch,ct]) le_rfl (fun x hx => (arc _ hx).trans ct)

theorem support_table {α : ℝ} (ha : ValidAngle α) :
    (∀ ν∈Icc (mainHigh α) (3*π/2), Maximizes ha ν P) ∧
    (∀ ν∈Icc (mainLow α) (mainHigh α), Maximizes ha ν (circleAt α ν)) ∧
    (∀ ν∈Icc (π-mainLow α) (mainLow α), Maximizes ha ν (T (cos α) (sin α))) ∧
    (∀ ν∈Icc (π-mainHigh α) (π-mainLow α),
      Maximizes ha ν (mirror (center (cos α) (sin α))+radius (cos α) (sin α) • direction ν)) ∧
    (∀ ν∈Icc (-π/2) (π-mainHigh α), Maximizes ha ν Q) := by
  obtain ⟨m,mt,tu,um,mh,ha',api,_,_,_⟩ := packet_order ha
  have lower : π/2 < mainLow α := by linarith
  have upper : mainHigh α<π := ha'.trans api
  have p (ν : ℝ) (h : ν∈Icc (mainHigh α) (3*π/2)) := (half_table ha
    (ν:=ν) ⟨by linarith [h.1],h.2⟩).1 h.1
  have a (ν : ℝ) (h : ν∈Icc (mainLow α) (mainHigh α)) := (half_table ha
    (ν:=ν) ⟨by linarith [h.1],by linarith [h.2,pi_pos]⟩).2.1 h
  have t (ν : ℝ) (lo : π/2 ≤ ν) (hi : ν ≤ mainLow α) := (half_table ha
    (ν:=ν) ⟨lo,by linarith [pi_pos]⟩).2.2 hi
  refine ⟨p,a,?_,?_,?_⟩
  · intro ν h
    rcases le_total (π/2) ν with h₁|h₁
    · exact t _ h₁ h.2
    · have e := maximizes_mirror (t (π-ν) (by linarith) (by linarith [h.1]))
      simpa [mirror,T] using e
  · intro ν h
    have e := maximizes_mirror (a (π-ν) ⟨by linarith [h.2],by linarith [h.1]⟩)
    have eq : mirror (circleAt α (π-ν))=mirror (center (cos α) (sin α))+radius (cos α) (sin α) • direction ν := by
      ext <;> simp [mirror,circleAt,direction,cos_pi_sub,sin_pi_sub]
      ring
    simpa only [sub_sub_cancel,eq] using e
  · intro ν h
    have e := maximizes_mirror (p (π-ν) ⟨by linarith [h.2],by linarith [h.1]⟩)
    have mir : mirror P=Q := by ext <;> norm_num [P,Q,mirror]
    simpa only [sub_sub_cancel,mir] using e

theorem support_of_maximizes {α ν : ℝ} {ha : ValidAngle α} {x : Point} (h : Maximizes ha ν x) :
    support (convexHull ℝ {y | Seen α ha y}) (direction ν)=dot (direction ν) x := by
  let u := direction ν
  let K := convexHull ℝ {y | Seen α ha y}
  have inside : K⊆{y | dot u y ≤ dot u x} :=
    convexHull_min (fun y hy => h.2 y hy) (convex_halfSpace_le (projection u).toLinearMap.isLinear _)
  have atX : x∈K := subset_convexHull ℝ _ h.1
  change sSup (dot u '' K)=dot u x
  have m : dot u x∈dot u '' K := ⟨x,atX,rfl⟩
  have bound : ∀ z∈dot u '' K, z ≤ dot u x := by rintro _ ⟨y,hy,rfl⟩; exact inside hy
  exact le_antisymm (csSup_le ⟨_,m⟩ bound) (le_csSup ⟨_,bound⟩ m)

end CurvedProof.Curved
end

section
namespace CurvedProof.Curved
open Real Set

private theorem symmetric_trace (f : ℝ → Point) (symm : ∀ t, f (1-t)=mirror (f t)) :
    range (fun t : Time => f (t:ℝ)) = f '' Icc 0 (1/2) ∪ mirror '' (f '' Icc 0 (1/2)) := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    by_cases h : (t:ℝ) ≤ 1/2
    · exact Or.inl ⟨_,⟨t.2.1,h⟩,rfl⟩
    · exact Or.inr ⟨f (1-t),⟨_,⟨by linarith [t.2.2],by linarith⟩,rfl⟩,by rw [← symm]; congr 1; ring⟩
  · rintro (⟨t,h,rfl⟩|⟨_,⟨t,h,rfl⟩,rfl⟩)
    · exact ⟨⟨t,⟨h.1,by linarith [h.2]⟩⟩,rfl⟩
    · exact ⟨⟨1-t,⟨by linarith [h.2],by linarith [h.1]⟩⟩,symm t⟩

theorem trace_at_eighty (ha : ValidAngle alpha80) :
    (path alpha80 ha).trace=(vPath (2*cos alpha80)).trace := by
  let c := cos alpha80
  let s := sin alpha80
  let W := walk c s
  let V (x : ℝ) : Point := (2*c*(x-1/2),2*c*sqrt 3*min x (1-x))
  let u (x : ℝ) := (clip (6*x)+clip (6*x-2))/4
  have ht : uT c s=(1/2,sqrt 3/2) := by
    rw [show uT c s=direction (3*alpha80-π) from tangent_direction alpha80,
      show 3*alpha80-π=π/3 by unfold alpha80; ring]
    simp [direction,cos_pi_div_three,sin_pi_div_three]
  have hd : arcAngle c s=0 := at_eighty.2.1
  have hℓ : straight c s=1/2 := at_eighty.2.2.1
  have arm0 (v : ℝ) : arm c s v =
      (-1/2+(clip v+clip (v-2))/4,sqrt 3*(clip v+clip (v-2))/4) := by
    ext <;> simp [arm,uP,hd,hℓ,ht,rotate,P,Jturn] <;> ring
  have wu (t : ℝ) : W (1-t)=mirror (W t) := by
    ext <;> simp [W,walk,mirror,T] <;> ring_nf; simp
  have vu (t : ℝ) : V (1-t)=mirror (V t) := by
    ext <;> simp [V,mirror,min_comm]
    ring
  have ur (x : ℝ) : u x∈Icc 0 (1/2) :=
    ⟨div_nonneg (add_nonneg (clip_nonneg _) (clip_nonneg _)) (by norm_num),by dsimp [u]; linarith [clip_le_one (6*x),clip_le_one (6*x-2)]⟩
  have left (x : ℝ) (hx : x∈Icc 0 (1/2)) : W x=V (u x) := by
    have ur' := (ur x).2
    change walk c s x=_
    have wx : walk c s x=(2*c) • arm c s (6*x) := by
      simpa only [show 6*x/6=x by ring] using walk_left ha (by linarith [hx.2] : 6*x ≤ 3)
    rw [wx,arm0]
    ext <;> simp [V,min_eq_left (show u x ≤ 1-u x by linarith),u] <;> ring_nf; simp
  have onto (y : ℝ) (hy : y∈Icc 0 (1/2)) : ∃ x∈Icc 0 (1/2:ℝ),u x=y := by
    rcases le_total y (1/4) with h|h
    · refine ⟨4*y/6,⟨by linarith [hy.1],by linarith⟩,?_⟩
      have e : 6*(4*y/6)=4*y := by ring
      simp [u,e,clip,min_eq_left (show 4*y ≤ 1 by linarith),max_eq_right (show 0 ≤ 4*y by linarith [hy.1]),
        min_eq_left (show 4*y-2 ≤ 1 by linarith),max_eq_left (show 4*y-2 ≤ 0 by linarith)]
    · refine ⟨(4*y+1)/6,⟨by linarith,by linarith [hy.2]⟩,?_⟩
      have e : 6*((4*y+1)/6)=4*y+1 := by ring
      have e' : 4*y+1-2=4*y-1 := by ring
      simp [u,e,e',clip,min_eq_right (show 1 ≤ 4*y+1 by linarith),min_eq_left (show 4*y-1 ≤ 1 by linarith [hy.2]),
        max_eq_right (show 0 ≤ 4*y-1 by linarith)]
  have images : W '' Icc 0 (1/2) = V '' Icc 0 (1/2) := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨u x,ur x,(left x hx).symm⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,hx,rfl⟩ := onto y hy
      exact ⟨x,hx,left x hx⟩
  change range (fun x : Time => W x)=range (fun x : Time => V x)
  rw [symmetric_trace W wu,symmetric_trace V vu,images]

end CurvedProof.Curved
end

namespace CurvedProof

theorem paper_result {α : ℝ} (hα : α ∈ Set.Icc alphaStar (4 * Real.pi / 9)) :
    let c := Real.cos α
    let s := Real.sin α
    let L := 8 * c * Curved.straight c s + 2 * s * Curved.arcAngle c s
    let γ := Curved.path α hα
    Escapes α γ ∧ γ.length = L ∧ IsLeast (escapeSpectrum α) L ∧ escapeLength α = L :=
  Curved.curved_endpoint_theorem hα

end CurvedProof


#check @CurvedProof.paper_result
assert_no_sorry CurvedProof.paper_result
#print axioms CurvedProof.paper_result

#check @CurvedProof.Curved.curved_endpoint_theorem
#check @CurvedProof.Curved.escape_length_formula
#check @CurvedProof.cStar_is_unique
#check @CurvedProof.Curved.path_length
#check @CurvedProof.Curved.candidate_escapes
#check @CurvedProof.Curved.support_table
#check @CurvedProof.Curved.trace_at_eighty
#check @CurvedProof.Curved.ordinary_order
#check @CurvedProof.Curved.calibration_cut_bound

assert_no_sorry CurvedProof.Curved.curved_endpoint_theorem
assert_no_sorry CurvedProof.Curved.escape_length_formula
assert_no_sorry CurvedProof.cStar_is_unique
assert_no_sorry CurvedProof.Curved.path_length
assert_no_sorry CurvedProof.Curved.candidate_escapes
assert_no_sorry CurvedProof.Curved.support_table
assert_no_sorry CurvedProof.Curved.trace_at_eighty
assert_no_sorry CurvedProof.Curved.ordinary_order
assert_no_sorry CurvedProof.Curved.calibration_cut_bound

#print axioms CurvedProof.Curved.curved_endpoint_theorem
#print axioms CurvedProof.Curved.escape_length_formula
#print axioms CurvedProof.cStar_is_unique
#print axioms CurvedProof.Curved.path_length
#print axioms CurvedProof.Curved.candidate_escapes
#print axioms CurvedProof.Curved.support_table
#print axioms CurvedProof.Curved.trace_at_eighty
#print axioms CurvedProof.Curved.ordinary_order
#print axioms CurvedProof.Curved.calibration_cut_bound

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, ci) in env.constants.toList do
    if `CurvedProof |>.isPrefixOf name then
      if let .axiomInfo _ := ci then throwError "project axiom {name}"
      if ci.isTheorem || (ci.isDefinition && !ci.isUnsafe) then
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "unexpected axiom {ax} in {name}"
        count := count + 1
  if count = 0 then throwError "empty project audit"
  logInfo m!"{count} named project declarations checked against propext, Classical.choice and Quot.sound"
