# Bellman’s Lost in a Forest problem for isosceles triangles near 80° and its connection to Moser’s worm problem

We provide a formal proof in Lean 4 that determines the shortest escape path in Bellman’s Lost in a Forest problem for isosceles triangles with base angles from approximately 78.8073° to 80°. The result also gives triangular covers for Moser’s worm problem. [Lean source](CurvedGeometricEndpoint.lean#L6550)

Leo Moser’s worm problem asks for the least area of a convex region that can cover every worm of length one. A worm is a continuous rectifiable curve in the plane. Each worm may be rotated and translated to fit the same region.

Richard Bellman’s *Lost in a Forest* problem starts with a traveller who knows the shape and size of a forest but knows neither their starting point nor their initial heading. What is the shortest path they can follow that guarantees reaching the boundary? A path guarantees escape precisely when no rotation and translation can place it entirely in the forest’s interior.

## The shortest escape path in an isosceles triangle near 80°

Let the two equal sides of the triangle have length one, let $T$ be a base angle, and let $E(T)$ be the shortest escape length. We determine $E(T)$ for every $T$ in the closed interval $[T_*,80^\circ]$, where $T_* \approx 78.8072888249^\circ$, and construct a path attaining that minimum.

For $T_* \leq T < 80^\circ$, a shortest escape path is the symmetric V-path. Its two arms meet at a sharp point. Each arm consists of two straight segments joined tangentially by a circular arc. At $80^\circ$ the arcs shrink to points. This is the Equilateral Triangle case. The path traces two sides of an equilateral triangle, each of length $2\cos 80^\circ$, so $E(80^\circ)=4\cos 80^\circ$.

The lower endpoint is $T_*=\arccos c_*$, where $c_*$ is the unique root in $(0.1941,0.1942)$ of

$$
16c^5-8c^4-20c^3+10c^2+4c-1=0.
$$

Write $c=\cos T$, $s=\sin T$, and $v=1-2c^2$. The exact minimum escape length is

$$
E(T)=2v-\frac{8s^2c(1-c)}{v}
+4s\arctan\!\left(\frac{-s(8c^3-6c+1)}{2+c-10c^2+8c^4}\right).
$$

The first two terms give the combined length of the four straight segments. The arctangent term gives the combined length of the two circular arcs.

## What this gives for Moser’s worm problem

For each base angle in the theorem, scale the triangle by $1/E(T)$. The resulting closed triangle covers every unit-length worm and has area $\sin T\cos T/E(T)^2$. To see why curves at the threshold fit, take any curve of length $E(T)$ and shrink it about one endpoint by a factor $0<r<1$. The shorter curve fits in the interior. As $r$ tends to one, the rotations and the images of that endpoint have a convergent subsequence. The limiting placement puts the full curve in the closed triangle.

A manuscript presenting the proof in mathematical prose will follow.

## Contact

For correspondence, contact Zhiyu An (Tianjin University) at 1024209010@tju.edu.cn or Xiaohua He (Nankai University) at xiaohuahe@mail.nankai.edu.cn.
