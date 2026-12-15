(function () {
  "use strict";
  const D = SITE,
    $ = (s) => document.querySelector(s);
  const fmt = (n, d = 0) =>
    n.toLocaleString("en-AU", {
      minimumFractionDigits: d,
      maximumFractionDigits: d,
    });
  const money = (n) => "$" + fmt(n);
  const css = (n) =>
    getComputedStyle(document.documentElement).getPropertyValue(n).trim();
  const COL = {
    available: css("--av"),
    held: css("--held"),
    sold: css("--sold"),
    sel: css("--sel"),
    hov: css("--hov"),
  };
  const STG = {
    1: css("--s1"),
    2: css("--s2"),
    3: css("--s3"),
    4: css("--s4"),
    5: css("--s5"),
  };
  const lotCol = (l) => (st.stg ? STG[l.stage] : COL[l.status]); // stage view or status colours
  const FONT = '"Hanken Grotesk","Helvetica Neue",Arial,sans-serif';
  const reduced = matchMedia("(prefers-reduced-motion: reduce)").matches;
  const centroid = (poly) => {
    let a = 0,
      cx = 0,
      cz = 0;
    for (let i = 0; i < poly.length; i++) {
      const p = poly[i],
        q = poly[(i + 1) % poly.length],
        f = p[0] * q[1] - q[0] * p[1];
      a += f;
      cx += (p[0] + q[0]) * f;
      cz += (p[1] + q[1]) * f;
    }
    a /= 2;
    return [cx / (6 * a), cz / (6 * a)];
  };
  const inPoly = (x, z, poly) => {
    let c = false;
    for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) {
      const a = poly[i],
        b = poly[j];
      if (
        a[1] > z !== b[1] > z &&
        x < ((b[0] - a[0]) * (z - a[1])) / (b[1] - a[1]) + a[0]
      )
        c = !c;
    }
    return c;
  };
  const segDist = (x, z, a, b) => {
    const dx = b[0] - a[0],
      dz = b[1] - a[1],
      t = Math.max(
        0,
        Math.min(
          1,
          ((x - a[0]) * dx + (z - a[1]) * dz) / (dx * dx + dz * dz || 1),
        ),
      );
    return Math.hypot(a[0] + dx * t - x, a[1] + dz * t - z);
  };
  const polyDist = (x, z, poly) => {
    let d = 1e9;
    for (let i = 0; i < poly.length; i++)
      d = Math.min(d, segDist(x, z, poly[i], poly[(i + 1) % poly.length]));
    return d;
  };
  function rng(seed) {
    return () => {
      seed = (seed + 0x6d2b79f5) | 0;
      let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }
  const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
  const STATUS = { available: "Available", held: "Held", sold: "Sold" };

  /* ---------- data ---------- */
  // a lot's sides: runs of edges within 30 degrees of each other count as one side (curved boundaries are many short edges)
  function sides(poly) {
    const E = poly.map((a, i) => {
      const b = poly[(i + 1) % poly.length];
      return {
        a,
        b,
        len: Math.hypot(b[0] - a[0], b[1] - a[1]),
        dir: Math.atan2(b[1] - a[1], b[0] - a[0]),
      };
    });
    const turn = (e, f) => {
      const d = Math.abs(f.dir - e.dir) % (2 * Math.PI);
      return d > Math.PI ? 2 * Math.PI - d : d;
    };
    let k = E.findIndex(
      (e, i) => turn(E[(i - 1 + E.length) % E.length], e) > Math.PI / 6,
    );
    if (k < 0) k = 0;
    const R = [...E.slice(k), ...E.slice(0, k)],
      G = [];
    R.forEach((e, i) => {
      if (i && turn(R[i - 1], e) <= Math.PI / 6) G[G.length - 1].push(e);
      else G.push([e]);
    });
    return G.map((g) => {
      const len = g.reduce((t, e) => t + e.len, 0);
      let h = len / 2,
        m = g[0].a;
      for (const e of g) {
        if (h <= e.len) {
          m = [
            e.a[0] + ((e.b[0] - e.a[0]) * h) / e.len,
            e.a[1] + ((e.b[1] - e.a[1]) * h) / e.len,
          ];
          break;
        }
        h -= e.len;
      }
      return { m, len };
    });
  }
  const sizeBand = (a) => (a < 1500 ? "s" : a < 2500 ? "m" : "l");
  // overall size: the smallest rectangle that holds the lot, squared to one of its own edges (not to north),
  // reported as width along the main road frontage x depth
  function lotBox(l) {
    const P = l.poly,
      n = P.length;
    let best = null;
    for (let i = 0; i < n; i++) {
      const a = P[i],
        b = P[(i + 1) % n],
        L = Math.hypot(b[0] - a[0], b[1] - a[1]);
      if (L < 0.5) continue;
      const u = [(b[0] - a[0]) / L, (b[1] - a[1]) / L];
      let s0 = 1e9,
        s1 = -1e9,
        t0 = 1e9,
        t1 = -1e9;
      for (const q of P) {
        const s = q[0] * u[0] + q[1] * u[1],
          t = -q[0] * u[1] + q[1] * u[0];
        s0 = Math.min(s0, s);
        s1 = Math.max(s1, s);
        t0 = Math.min(t0, t);
        t1 = Math.max(t1, t);
      }
      const A = (s1 - s0) * (t1 - t0);
      if (!best || A < best.A - 1e-6) best = { A, u, a: s1 - s0, b: t1 - t0 };
    }
    const f = (l.front || []).slice().sort((x, y) => y.L - x.L)[0];
    if (f) {
      const a = P[f.i],
        b = P[(f.i + 1) % n],
        L = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1,
        par = Math.abs(
          ((b[0] - a[0]) * best.u[0] + (b[1] - a[1]) * best.u[1]) / L,
        );
      return par >= Math.SQRT1_2
        ? { w: best.a, d: best.b }
        : { w: best.b, d: best.a };
    }
    return { w: Math.max(best.a, best.b), d: Math.min(best.a, best.b) };
  }
  const lots = D.lots.map((l) =>
    Object.assign(
      {},
      l,
      {
        c: centroid(l.poly),
        edges: sides(l.poly),
        size: sizeBand(l.area),
      },
      lotBox(l),
    ),
  );
  const bySize = [...lots].sort((a, b) => b.area - a.area);
  lots.forEach((p) => (p.rank = bySize.indexOf(p) + 1));
  const byId = (id) => lots.find((p) => p.id === id);

  /* ---------- site plan for each lot (illustrative): which way it faces, where the driveway goes, the building ---------- */
  // Frontage: the plan's road-reserve edges of the lot. Prefer the estate road side with a crossover drawn on the plan
  // (runs of about 6 m on the layout plan), then the longest estate-road side; lots that only front License Road face north.
  function frontage(l) {
    const P = l.poly,
      n = P.length,
      F = l.front.slice().sort((a, b) => a.i - b.i);
    const dirOf = (i) => {
      const a = P[i],
        b = P[(i + 1) % n];
      return Math.atan2(b[1] - a[1], b[0] - a[0]);
    };
    const turn = (a, b) => {
      const d = Math.abs(a - b) % (2 * Math.PI);
      return d > Math.PI ? 2 * Math.PI - d : d;
    };
    const groups = [];
    F.forEach((f) => {
      const g = groups[groups.length - 1];
      if (
        g &&
        (g.last + 1) % n === f.i &&
        turn(dirOf(g.last), dirOf(f.i)) < (Math.PI * 25) / 180
      ) {
        g.e.push(f);
        g.last = f.i;
      } else groups.push({ e: [f], last: f.i });
    });
    if (groups.length > 1) {
      const a = groups[0],
        z = groups[groups.length - 1];
      if (
        (z.last + 1) % n === a.e[0].i &&
        turn(dirOf(z.last), dirOf(a.e[0].i)) < (Math.PI * 25) / 180
      ) {
        z.e.push(...a.e);
        z.last = a.last;
        groups.shift();
      }
    }
    groups.forEach((g) => {
      g.L = g.e.reduce((s, f) => s + f.L, 0);
      g.internal = g.e.reduce((s, f) => s + f.L * f.internal, 0) / g.L;
      const a = P[g.e[0].i],
        b = P[(g.last + 1) % n];
      g.a = a;
      g.b = b;
      const dx = b[0] - a[0],
        dz = b[1] - a[1],
        len = Math.hypot(dx, dz);
      g.u = [dx / len, dz / len];
      let v = [-g.u[1], g.u[0]];
      const m = [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2];
      if (!inPoly(m[0] + v[0] * 2, m[1] + v[1] * 2, P)) v = [-v[0], -v[1]];
      g.v = v;
      g.xo = [];
      g.e.forEach((f) => {
        const p = P[f.i],
          q = P[(f.i + 1) % n],
          el = Math.hypot(q[0] - p[0], q[1] - p[1]);
        f.xo.forEach(([c, run]) => {
          if (run >= 5 && run <= 9) {
            const x = p[0] + ((q[0] - p[0]) * c) / el,
              z = p[1] + ((q[1] - p[1]) * c) / el;
            g.xo.push({ x, z, run });
          }
        });
      });
    });
    const internal = groups.filter((g) => g.internal >= 0.5);
    let g;
    // v3.2: the building faces a side with a crossover drawn on the plan: an estate road one first, else an outer road one (License Road, lots 145-151)
    const xoI = internal.filter((g) => g.xo.length),
      xoAny = groups.filter((g) => g.xo.length);
    if (xoI.length) g = xoI.sort((a, b) => b.L - a.L)[0];
    else if (xoAny.length) g = xoAny.sort((a, b) => b.L - a.L)[0];
    else if (internal.length) g = internal.sort((a, b) => b.L - a.L)[0];
    else g = groups.sort((a, b) => (a.v[1] > b.v[1] ? -1 : 1))[0]; // outward normal = -v; most northward-facing
    return { g, groups };
  }

  // largest rectangle inside the lot (kept 0.6 m off the boundary) in a given frame, by scanning a grid of C metres
  function bigRect(l, o, u, v, C) {
    C = C || 0.5;
    const loc = l.poly.map((p) => {
      const dx = p[0] - o[0],
        dz = p[1] - o[1];
      return [dx * u[0] + dz * u[1], dx * v[0] + dz * v[1]];
    });
    const ss = loc.map((p) => p[0]),
      ts = loc.map((p) => p[1]),
      s0 = Math.min(...ss),
      t0 = Math.min(...ts);
    const ns = Math.ceil((Math.max(...ss) - s0) / C),
      nt = Math.ceil((Math.max(...ts) - t0) / C),
      h = new Array(ns).fill(0);
    let best = { a: 0 };
    for (let j = 0; j < nt; j++) {
      const t = t0 + (j + 0.5) * C;
      for (let i = 0; i < ns; i++) {
        const s = s0 + (i + 0.5) * C;
        h[i] = inPoly(s, t, loc) && polyDist(s, t, loc) >= 0.6 ? h[i] + 1 : 0;
      }
      const st = [];
      for (let i = 0; i <= ns; i++) {
        const hi = i < ns ? h[i] : 0;
        let start = i;
        while (st.length && st[st.length - 1][1] >= hi) {
          const [k, hk] = st.pop();
          const a = hk * (i - k);
          if (a > best.a) best = { a, i0: k, i1: i, j0: j - hk + 1, j1: j + 1 };
          start = k;
        }
        st.push([start, hi]);
      }
    }
    return {
      loc,
      a: best.a * C * C,
      s0: s0 + best.i0 * C,
      s1: s0 + best.i1 * C,
      t0: t0 + best.j0 * C,
      t1: t0 + best.j1 * C,
    };
  }

  // The building grid: try every lot edge direction (and the frontage), keep the one that fits the biggest rectangle
  // (a near-tie goes to the frontage), then turn the frame so the rectangle's front faces the lot's road frontage.
  function frameFor(l, g) {
    const P = l.poly,
      n = P.length,
      angs = [Math.atan2(g.u[1], g.u[0])];
    for (let i = 0; i < n; i++) {
      const a = P[i],
        b = P[(i + 1) % n];
      if (Math.hypot(b[0] - a[0], b[1] - a[1]) < 6) continue;
      const t = Math.atan2(b[1] - a[1], b[0] - a[0]);
      if (
        !angs.some((x) => {
          const d = Math.abs(
            (((t - x) % (Math.PI / 2)) + Math.PI / 2) % (Math.PI / 2),
          );
          return d < 0.05 || d > Math.PI / 2 - 0.05;
        })
      )
        angs.push(t);
    }
    const O = [0, 0],
      cand = angs.map((t, k) => {
        const u = [Math.cos(t), Math.sin(t)],
          v = [-u[1], u[0]];
        return { u, v, k, a: bigRect(l, O, u, v, 1).a };
      });
    const top = Math.max(...cand.map((c) => c.a)),
      pick =
        cand[0].a >= top * 0.97 ? cand[0] : cand.sort((a, b) => b.a - a.a)[0];
    const r0 = bigRect(l, O, pick.u, pick.v, 0.5),
      u0 = pick.u,
      v0 = pick.v;
    // which side of the rectangle faces the frontage (outward frontage normal = -g.v)
    const out = [-g.v[0], -g.v[1]],
      S = [
        [-v0[0], -v0[1]],
        [v0[0], v0[1]],
        [-u0[0], -u0[1]],
        [u0[0], u0[1]],
      ];
    const W = (p) => [u0[0] * p[0] + v0[0] * p[1], u0[1] * p[0] + v0[1] * p[1]]; // rectangle corners back to world
    const C4 = [
      W([r0.s0, r0.t0]),
      W([r0.s1, r0.t0]),
      W([r0.s1, r0.t1]),
      W([r0.s0, r0.t1]),
    ];
    // score each side of the rectangle by how much of it looks straight out onto a road (the plan's frontage edges):
    // curved and corner lots can't just face the average frontage direction, or the office ends up facing a neighbour
    const road = new Set(l.front.map((f) => f.i)),
      main = new Set(g.e.map((f) => f.i));
    const xoE = new Set(
      g.e
        .filter((f) => f.xo.some(([c, run]) => run >= 5 && run <= 9))
        .map((f) => f.i),
    ); // edges with a crossover drawn on the plan
    const hit = (c, d) => {
      let bi = -1,
        bd = 1e9;
      for (let i = 0; i < n; i++) {
        const a = P[i],
          b = P[(i + 1) % n],
          dx = b[0] - a[0],
          dz = b[1] - a[1],
          den = d[0] * dz - d[1] * dx;
        if (Math.abs(den) < 1e-9) continue;
        const t = ((a[0] - c[0]) * dz - (a[1] - c[1]) * dx) / den,
          s = ((a[0] - c[0]) * d[1] - (a[1] - c[1]) * d[0]) / den;
        if (t > 0 && s >= -0.01 && s <= 1.01 && t < bd) {
          bd = t;
          bi = i;
        }
      }
      return bi;
    };
    const ends = [
      [C4[0], C4[1]],
      [C4[2], C4[3]],
      [C4[3], C4[0]],
      [C4[1], C4[2]],
    ];
    const score = S.map((nrm, i) => {
      let sc = 0;
      for (let k = 1; k <= 9; k++) {
        const f = k / 10,
          [p, q] = ends[i],
          c = [p[0] + (q[0] - p[0]) * f, p[1] + (q[1] - p[1]) * f],
          e = hit(c, nrm);
        sc +=
          (main.has(e) ? 1.2 : road.has(e) ? 1 : 0) + (xoE.has(e) ? 1.5 : 0);
      }
      return sc + 0.01 * (nrm[0] * out[0] + nrm[1] * out[1]);
    });
    const k = score.indexOf(Math.max(...score)),
      faced = new Set();
    for (let j = 1; j <= 19; j++) {
      const [p, q] = ends[k],
        c = [p[0] + ((q[0] - p[0]) * j) / 20, p[1] + ((q[1] - p[1]) * j) / 20],
        e = hit(c, S[k]);
      if (road.has(e)) faced.add(e);
    }
    const v = [-S[k][0], -S[k][1]],
      u = [v[1], -v[0]];
    const ls = C4.map((p) => p[0] * u[0] + p[1] * u[1]),
      lt = C4.map((p) => p[0] * v[0] + p[1] * v[1]);
    const smin = Math.min(...ls),
      tmin = Math.min(...lt),
      o = [u[0] * smin + v[0] * tmin, u[1] * smin + v[1] * tmin];
    return {
      o,
      u,
      v,
      faced,
      r: {
        s0: 0,
        s1: Math.max(...ls) - smin,
        t0: 0,
        t1: Math.max(...lt) - tmin,
      },
    };
  }

  function planLot(l) {
    const { g, groups } = frontage(l),
      R = rng(l.id * 97 + 13),
      { o, u, v, r, faced } = frameFor(l, g);
    const P = (s, t) => [
      o[0] + u[0] * s + v[0] * t,
      o[1] + u[1] * s + v[1] * t,
    ];
    const rect = (a0, a1, b0, b1) => [
      P(a0, b0),
      P(a1, b0),
      P(a1, b1),
      P(a0, b1),
    ];
    const Wd = r.s1 - r.s0,
      Dp = r.t1 - r.t0;
    r.loc = l.poly.map((p) => {
      const dx = p[0] - o[0],
        dz = p[1] - o[1];
      return [dx * u[0] + dz * u[1], dx * v[0] + dz * v[1]];
    });
    const plan = { l, o, u, v, P, rect, g, groups, r, R, faced };
    // crossover (driveway) position along the frontage, from the plan where it shows one
    let sc = null,
      dw = 7;
    const xoFront = g.xo.filter(
      (x) => (x.x - o[0]) * v[0] + (x.z - o[1]) * v[1] < 2,
    ); // only a crossover on the side the building faces
    if (xoFront.length) {
      const x = xoFront.sort(
        (a, b) => Math.abs(a.run - 6.5) - Math.abs(b.run - 6.5),
      )[0];
      sc = (x.x - o[0]) * u[0] + (x.z - o[1]) * u[1];
      dw = clamp(x.run, 6, 8);
      plan.X = [x.x, x.z];
    }
    const front = Wd > 52 || Wd > 1.2 * Dp; // wide lots load from the front
    plan.layout = front ? "front" : "side";
    const fz = Dp >= 42 ? 14.6 : 12; // 3 m landscaping + 5.4 m stalls + aisle
    if (!front) {
      const hw = clamp(Wd * 0.3, 8.5, 14);
      const left = sc !== null ? sc < (r.s0 + r.s1) / 2 : l.id % 2 === 0;
      plan.left = left;
      plan.hs = left ? [r.s0, r.s0 + hw] : [r.s1 - hw, r.s1];
      if (sc === null) sc = (plan.hs[0] + plan.hs[1]) / 2;
      let bt0 = r.t0 + fz;
      const bt1 = r.t1 - 3;
      if (bt1 - bt0 < 15) bt0 = Math.max(r.t0 + 9, bt1 - 15);
      plan.b = {
        s0: left ? r.s0 + hw : r.s0 + 1,
        s1: left ? r.s1 - 1 : r.s1 - hw,
        t0: bt0,
        t1: bt1,
      };
    } else {
      const ap = Dp >= 50 ? 18 : 14;
      // the front stays clear of the staff stalls: 3 m landscaping + 5.4 m stalls + a 2 m path (on shallow lots this
      // makes a shallower building rather than parking inside it, as v1 did on lots 151 and 178)
      const bt1 = r.t1 - 3,
        bt0 = Math.max(Math.min(r.t0 + ap, bt1 - 18), r.t0 + 10.4);
      plan.b = { s0: r.s0 + 1, s1: r.s1 - 1, t0: bt0, t1: bt1 };
      plan.left = sc !== null ? sc > (r.s0 + r.s1) / 2 : l.id % 2 === 1; // office at the end away from the driveway
      if (sc === null) sc = plan.left ? r.s1 - 10 : r.s0 + 10;
    }
    plan.sc = clamp(sc, r.s0 + dw / 2, r.s1 - dw / 2);
    plan.dw = dw;
    plan.fz = fz;
    // where the driveway meets the frontage: the plan's crossover, or the nearest point on the frontage
    if (!plan.X) {
      const q = P(plan.sc, r.t0);
      let bd = 1e9;
      l.front.forEach((f) => {
        const a = l.poly[f.i],
          c = l.poly[(f.i + 1) % l.poly.length],
          dx = c[0] - a[0],
          dz = c[1] - a[1],
          tt = clamp(
            ((q[0] - a[0]) * dx + (q[1] - a[1]) * dz) /
              (dx * dx + dz * dz || 1),
            0,
            1,
          ),
          p = [a[0] + dx * tt, a[1] + dz * tt],
          d = Math.hypot(p[0] - q[0], p[1] - q[1]);
        if (d < bd) {
          bd = d;
          plan.X = p;
        }
      });
    }
    // the lot's extent across the frame at a given depth (for gates and fences that run to the boundary)
    plan.sAt = (t) => {
      const xs = [];
      r.loc.forEach((a, i) => {
        const c = r.loc[(i + 1) % r.loc.length];
        if ((a[1] - t) * (c[1] - t) < 0)
          xs.push(a[0] + ((c[0] - a[0]) * (t - a[1])) / (c[1] - a[1]));
      });
      return xs.length ? [Math.min(...xs), Math.max(...xs)] : [r.s0, r.s1];
    };
    const b = plan.b,
      bw = b.s1 - b.s0,
      bd = b.t1 - b.t0;
    plan.H = bw * bd > 2000 ? 10.5 : bw * bd > 900 ? 9.5 : 8.5; // wall height to the parapet
    // office: two storeys at the front corner away from the trucks
    const ow = clamp(bw * 0.42, 7, 15),
      od = clamp(bd * 0.24, 6.5, 10);
    plan.off =
      plan.layout === "side"
        ? plan.left
          ? { s0: b.s1 - ow, s1: b.s1 }
          : { s0: b.s0, s1: b.s0 + ow }
        : plan.left
          ? { s0: b.s0, s1: b.s0 + ow }
          : { s0: b.s1 - ow, s1: b.s1 };
    plan.off.t0 = b.t0;
    plan.off.t1 = b.t0 + od;
    plan.off.h = 7.4;
    // roller doors: on the hardstand side (side-loaded) or across the warehouse front (front-loaded)
    const big = bw * bd > 1100,
      rw = big ? 5 : 4,
      rh = Math.min(big ? 6 : 5, plan.H - 2.6);
    plan.doors = [];
    if (plan.layout === "side") {
      const a = b.t0 + od + 3,
        z = b.t1 - 2,
        n = clamp(Math.floor((z - a) / 13), 1, 4),
        step = (z - a) / n;
      for (let k = 0; k < n; k++)
        plan.doors.push({
          face: plan.left ? "s0" : "s1",
          at: a + step * (k + 0.5),
          w: rw,
          h: rh,
        });
    } else {
      const a = plan.left ? plan.off.s1 + 3 : b.s0 + 2,
        z = plan.left ? b.s1 - 2 : plan.off.s0 - 3,
        n = clamp(Math.floor((z - a) / 12), 1, 6),
        step = (z - a) / n;
      for (let k = 0; k < n; k++)
        plan.doors.push({
          face: "t0",
          at: a + step * (k + 0.5),
          w: rw,
          h: rh,
        });
    }
    // car stalls (2.6 x 5.4 m), nose to the landscaping strip
    plan.stalls = [];
    const st0 = r.t0 + 3;
    const span =
      plan.layout === "side"
        ? [b.s0, b.s1]
        : [plan.off.s0 - 6, plan.off.s1 + 6];
    for (let s = span[0] + 0.3; s + 2.6 <= span[1] - 0.3; s += 2.6) {
      const m = s + 1.3;
      if (Math.abs(m - plan.sc) < plan.dw / 2 + 1.6) continue;
      if (m < r.s0 + 1 || m > r.s1 - 1) continue;
      plan.stalls.push(m);
    }
    plan.st0 = st0;
    // the stall nearest the office entry is the accessible one
    const offMid = (plan.off.s0 + plan.off.s1) / 2;
    plan.accStall = plan.stalls.length
      ? plan.stalls.reduce((a, m) =>
          Math.abs(m - offMid) < Math.abs(a - offMid) ? m : a,
        )
      : null;
    // finishes (illustrative): white walls in slightly different whites, one accent per lot
    const WALL = [
      "#F7F7F4",
      "#F4F4F1",
      "#F1F1ED",
      "#F6F5F1",
      "#EFEFEB",
      "#FAFAF8",
      "#F3F2EE",
    ];
    const ACC = [
      "#1F4E79",
      "#2E6F60",
      "#B4532A",
      "#C08A1E",
      "#3D4E5C",
      "#7A2E35",
      "#2F3F52",
      "#5E7A3A",
      "#205A6E",
      "#8A5A2B",
    ];
    plan.wall = WALL[Math.floor(R() * WALL.length)];
    plan.acc = ACC[Math.floor(R() * ACC.length)];
    plan.solar = R() < 0.45;
    plan.truck = R() < 0.45;
    plan.canopy = plan.layout === "side" && bd > 26 && R() < 0.6;
    return plan;
  }
  lots.forEach((l) => (l.plan = planLot(l)));

  /* ---------- state ---------- */
  const st = {
    stg: false,
    status: new Set(),
    stage: new Set(),
    sel: null,
    hover: null,
    sort: "id",
    bld: true,
    sta: true,
    lab: true,
    dim: true,
    acc: true,
    wfov: 62,
  };
  const match = (p) =>
    (!st.status.size || st.status.has(p.status)) &&
    (!st.stage.size || st.stage.has(p.stage));
  function track(ev, props) {
    try {
      (window.dataLayer = window.dataLayer || []).push(
        Object.assign({ event: "masterplan_" + ev }, props || {}),
      );
      if (window.fbq)
        window.fbq("trackCustom", "Masterplan_" + ev, props || {});
    } catch (_) {}
  }

  /* ---------- rail ---------- */
  function chip(host, key, label, n, sw, set, kind) {
    const b = document.createElement("button");
    b.type = "button";
    b.className = "chip";
    b.setAttribute("aria-pressed", "false");
    b.innerHTML =
      (sw ? `<i style="background:${sw}"></i>` : "") + label + ` <em>${n}</em>`;
    b.onclick = () => {
      set.has(key) ? set.delete(key) : set.add(key);
      b.setAttribute("aria-pressed", set.has(key));
      track("filter", { kind, key: String(key), on: set.has(key) });
      refresh();
    };
    host.appendChild(b);
  }
  ["available", "held", "sold"].forEach((k) =>
    chip(
      $("#fStatus"),
      k,
      STATUS[k],
      lots.filter((p) => p.status === k).length,
      COL[k],
      st.status,
      "status",
    ),
  );
  [1, 2, 3, 4, 5].forEach((k) =>
    chip(
      $("#fStage"),
      k,
      "Stage " + k,
      lots.filter((p) => p.stage === k).length,
      STG[k],
      st.stage,
      "stage",
    ),
  );
  $("#priceNote").textContent =
    `Price list: $${fmt(D.pricePerM2)} per m² on every lot. Prices are shown for available lots.`;
  $("#sort").onclick = () => {
    st.sort = st.sort === "id" ? "size" : "id";
    $("#sort").textContent =
      st.sort === "id" ? "Sort by size" : "Sort by lot number";
    drawList();
  };
  $("#clear").onclick = () => {
    st.status.clear();
    st.stage.clear();
    document
      .querySelectorAll(".chip")
      .forEach((c) => c.setAttribute("aria-pressed", "false"));
    refresh();
  };

  /* Mobile lot information behaves like a native bottom sheet. */
  const app = $("#app"),
    rail = $("#rail"),
    railHandle = $("#railHandle"),
    railMq = matchMedia("(max-width:820px)"),
    railLandscapeMq = matchMedia(
      "(max-width:820px) and (max-height:500px) and (orientation:landscape)",
    );
  let railState = "mid",
    railWasMobile = false,
    railDrag = null,
    ignoreRailClick = false;
  const railSnaps = () => {
    const h = Math.max(1, app.clientHeight),
      peek = 52,
      mid = railLandscapeMq.matches
        ? clamp(h * 0.42, 112, 150)
        : clamp(h * 0.4, 190, 330),
      full = Math.max(mid, Math.min(h * 0.78, h - 72));
    return { peek, mid, full };
  };
  const railHeight = () => {
    const value = parseFloat(
      getComputedStyle(app).getPropertyValue("--mobile-rail-visible"),
    );
    return Number.isFinite(value) ? value : railSnaps()[railState];
  };
  function setRailState(next, scrollTarget) {
    if (!railMq.matches) return;
    railState = next in railSnaps() ? next : "mid";
    app.style.setProperty(
      "--mobile-rail-visible",
      railSnaps()[railState] + "px",
    );
    rail.dataset.sheet = railState;
    document.body.classList.toggle("rail-full", railState === "full");
    document.body.classList.toggle("rail-peek", railState === "peek");
    railHandle.setAttribute("aria-expanded", railState === "full");
    railHandle.setAttribute(
      "aria-label",
      railState === "peek"
        ? "Open lot information"
        : railState === "full"
          ? "Reduce lot information"
          : "Expand lot information",
    );
    if (scrollTarget) {
      const scrollRail = () => {
        if (scrollTarget === "detail" && !st.sel) return;
        const top =
          scrollTarget === "detail"
            ? Math.max(
                0,
                $("#detailSec").offsetTop - railHandle.offsetHeight - 14,
              )
            : 0;
        rail.scrollTo({ top, behavior: reduced ? "auto" : "smooth" });
      };
      requestAnimationFrame(scrollRail);
      if (scrollTarget === "detail" && !reduced) setTimeout(scrollRail, 380);
    }
  }
  function syncRail() {
    if (!railMq.matches) {
      railWasMobile = false;
      app.style.removeProperty("--mobile-rail-visible");
      rail.removeAttribute("data-sheet");
      document.body.classList.remove(
        "rail-full",
        "rail-peek",
        "rail-dragging",
      );
      railHandle.setAttribute("aria-expanded", "false");
      railHandle.setAttribute("aria-label", "Expand lot information");
      return;
    }
    if (!railWasMobile) {
      railState = st.sel ? "full" : railLandscapeMq.matches ? "peek" : "mid";
      railWasMobile = true;
    }
    setRailState(railState);
  }
  function syncRailSelection(p) {
    if (!railMq.matches) return;
    const next = p && railState === "full" ? "full" : "mid";
    setRailState(next, p ? "detail" : "top");
  }
  railHandle.addEventListener("pointerdown", (event) => {
    if (!railMq.matches || event.button !== 0) return;
    railDrag = {
      id: event.pointerId,
      startY: event.clientY,
      startHeight: railHeight(),
      lastY: event.clientY,
      lastTime: performance.now(),
      velocity: 0,
      moved: false,
    };
    rail.classList.add("dragging");
    document.body.classList.add("rail-dragging");
    railHandle.setPointerCapture(event.pointerId);
  });
  railHandle.addEventListener("pointermove", (event) => {
    if (!railDrag || event.pointerId !== railDrag.id) return;
    const now = performance.now(),
      dy = event.clientY - railDrag.startY,
      next = clamp(
        railDrag.startHeight - dy,
        railSnaps().peek,
        railSnaps().full,
      ),
      elapsed = Math.max(1, now - railDrag.lastTime);
    railDrag.velocity = (railDrag.lastY - event.clientY) / elapsed;
    railDrag.lastY = event.clientY;
    railDrag.lastTime = now;
    railDrag.moved ||= Math.abs(dy) > 4;
    app.style.setProperty("--mobile-rail-visible", next + "px");
    event.preventDefault();
  });
  const finishRailDrag = (event) => {
    if (!railDrag || event.pointerId !== railDrag.id) return;
    const drag = railDrag,
      height = railHeight(),
      snaps = railSnaps(),
      options = ["peek", "mid", "full"];
    railDrag = null;
    rail.classList.remove("dragging");
    document.body.classList.remove("rail-dragging");
    if (!drag.moved) return;
    let next;
    if (Math.abs(drag.velocity) > 0.35) {
      const current = options.indexOf(railState);
      next =
        drag.velocity > 0
          ? options[Math.min(options.length - 1, current + 1)]
          : options[Math.max(0, current - 1)];
    } else {
      next = options.reduce((best, name) =>
        Math.abs(snaps[name] - height) < Math.abs(snaps[best] - height)
          ? name
          : best,
      );
    }
    ignoreRailClick = true;
    setRailState(next);
    setTimeout(() => (ignoreRailClick = false), 0);
  };
  railHandle.addEventListener("pointerup", finishRailDrag);
  railHandle.addEventListener("pointercancel", finishRailDrag);
  railHandle.addEventListener("click", () => {
    if (ignoreRailClick || !railMq.matches) return;
    setRailState(
      railState === "peek" ? "mid" : railState === "mid" ? "full" : "mid",
    );
  });
  addEventListener("resize", syncRail);
  if (railMq.addEventListener) railMq.addEventListener("change", syncRail);
  else railMq.addListener(syncRail);
  syncRail();

  function drawList() {
    const host = $("#list");
    host.textContent = "";
    const shown = lots
      .filter(match)
      .sort((a, b) => (st.sort === "id" ? a.id - b.id : b.area - a.area));
    // grouped by stage: a heading per stage (with its lot and available counts), its lots underneath
    [1, 2, 3, 4, 5].forEach((sg) => {
      const ls = shown.filter((p) => p.stage === sg);
      if (!ls.length) return;
      const h = document.createElement("div");
      h.className = "stagehead";
      h.setAttribute("role", "heading");
      h.setAttribute("aria-level", "3");
      const av = ls.filter((p) => p.status === "available").length;
      h.innerHTML = `<b><i style="background:${STG[sg]}"></i>Stage ${sg}</b><span>${ls.length} lot${ls.length > 1 ? "s" : ""} · ${av} available</span>`;
      host.appendChild(h);
      ls.forEach((p) => {
        const r = document.createElement("button");
        r.type = "button";
        r.className = "row" + (st.sel === p ? " sel" : "");
        r.dataset.id = p.id;
        r.innerHTML = `<b>Lot ${p.id}</b><span class="a"><i style="background:${st.stg ? STG[p.stage] : COL[p.status]}"></i>${fmt(p.area)} m²</span><span class="t">${p.status === "available" ? money(p.price) : STATUS[p.status]}</span>`;
        r.onclick = () => select(p, true);
        host.appendChild(r);
      });
    });
    $("#empty").style.display = shown.length ? "none" : "block";
    $("#sCount").textContent = shown.length;
    $("#sArea").textContent = fmt(shown.reduce((s, p) => s + p.area, 0));
    $("#sAv").textContent = shown.filter(
      (p) => p.status === "available",
    ).length;
  }
  const ord = (n) =>
    n +
    ["th", "st", "nd", "rd"][
      n % 100 > 10 && n % 100 < 14 ? 0 : n % 10 < 4 ? n % 10 : 0
    ];
  const r5 = (v) => fmt(Math.round(v / 5) * 5);
  const r1 = (v) => fmt(Math.round(v));
  function summary(p) {
    const pr =
      p.status === "available"
        ? `${money(p.price)} ($${fmt(D.pricePerM2)}/m², price list)`
        : STATUS[p.status];
    return `Diggers Rest Business Park, Lot ${p.id}: ${fmt(p.area)} m², Stage ${p.stage}. ${pr}. 140 Diggers Rest-Coimadai Road, Diggers Rest VIC 3427. Subject to survey and availability.`;
  }
  function copy(text, btn, label) {
    const done = (ok) => {
      btn.textContent = ok ? "Copied" : "Copy not available here";
      setTimeout(() => {
        if (btn.isConnected) btn.textContent = label;
      }, 1600);
    };
    try {
      navigator.clipboard.writeText(text).then(
        () => done(true),
        () => done(false),
      );
    } catch (_) {
      done(false);
    }
  }
  let framed = true;
  try {
    framed = window.top !== window.self;
  } catch (_) {}
  // v2.9: the outer road is named by where the frontage is (north: License Road, south: Diggers Rest-Coimadai Road),
  // and the longest straight run is the longest frontage run, not the one the illustrative building faces
  // v3.1: the total now includes the curved stretches that face a road (missing on 8 lots before), and the second figure
  // is worded for what it measures: the longest unbroken stretch of frontage (it can follow a curve), not a straight side
  function frontText(p) {
    const gs = p.plan.groups,
      tot = gs.reduce((a, x) => a + x.L, 0),
      top = Math.max(...gs.map((x) => x.L));
    const roadOf = (x) => {
      const mx = (x.a[0] + x.b[0]) / 2,
        mz = (x.a[1] + x.b[1]) / 2;
      return x.internal >= 0.5 ? 0 : mz > coimZ(mx) - 30 ? 2 : 1;
    };
    const names = [
      "an estate road",
      "License Road",
      "Diggers Rest-Coimadai Road",
    ].filter((_, k) => gs.some((x) => roadOf(x) === k));
    const road =
      names.length > 1
        ? names.slice(0, -1).join(", ") + " and " + names[names.length - 1]
        : names[0];
    return (
      `about ${r1(tot)} m to ${road}` +
      (tot - top >= 5 ? ` (longest continuous stretch about ${r1(top)} m)` : "")
    );
  }
  const ENQUIRY_ENDPOINT = "https://api.web3forms.com/submit";
  const MELBOURNE_TIME_ZONE = "Australia/Melbourne";
  function enquiryDate(date) {
    return new Intl.DateTimeFormat("en-AU", {
      timeZone: MELBOURNE_TIME_ZONE,
      day: "numeric",
      month: "long",
      year: "numeric",
    }).format(date);
  }
  function enquiryDateTime(date) {
    return new Intl.DateTimeFormat("en-AU", {
      timeZone: MELBOURNE_TIME_ZONE,
      day: "numeric",
      month: "long",
      year: "numeric",
      hour: "numeric",
      minute: "2-digit",
      timeZoneName: "short",
    }).format(date);
  }
  function enquiryForm(p) {
    return `<form class="enquiry-form" id="enquiryForm" action="${ENQUIRY_ENDPOINT}" method="post">
      <div class="enquiry-form__intro">
        <h4>Enquire about Lot ${p.id}</h4>
        <p>Complete the form and the sales team will get back to you.</p>
      </div>
      <label for="enquiryName">Name <span aria-hidden="true">*</span></label>
      <input id="enquiryName" name="name" type="text" autocomplete="name" maxlength="100" required />
      <label for="enquiryPhone">Contact number <span aria-hidden="true">*</span></label>
      <input id="enquiryPhone" name="phone" type="tel" autocomplete="tel" inputmode="tel" minlength="8" maxlength="30" required />
      <label for="enquiryEmail">Email <span aria-hidden="true">*</span></label>
      <input id="enquiryEmail" name="email" type="email" autocomplete="email" maxlength="254" required />
      <fieldset class="enquiry-form__choice">
        <legend>Buy or Lease <span aria-hidden="true">*</span></legend>
        <label><input name="buy_or_lease" type="radio" value="Buy" required />Buy</label>
        <label><input name="buy_or_lease" type="radio" value="Lease" required />Lease</label>
      </fieldset>
      <label for="enquiryMessage">Message <small>Optional</small></label>
      <textarea id="enquiryMessage" name="customer_message" rows="4" maxlength="2000"></textarea>
      <label class="enquiry-form__bot" aria-hidden="true">Leave this field empty<input name="botcheck" type="checkbox" tabindex="-1" autocomplete="off" /></label>
      <button class="btn pri enquiry-form__submit" type="submit">Submit enquiry</button>
      <p class="enquiry-form__status" role="status" aria-live="polite"></p>
    </form>`;
  }
  async function sendEnquiry(event, p) {
    event.preventDefault();
    const form = event.currentTarget;
    if (!form.reportValidity()) return;

    const status = form.querySelector(".enquiry-form__status"),
      submit = form.querySelector(".enquiry-form__submit"),
      accessKey = String(
        window.DIGGERS_CONFIG?.web3FormsAccessKey || "",
      ).trim();
    status.className = "enquiry-form__status";
    if (!accessKey) {
      status.textContent =
        "Online enquiries are being configured. Please call 1300 762 532.";
      status.classList.add("is-error");
      return;
    }

    const payload = new FormData(form),
      name = String(payload.get("name") || "").trim(),
      phone = String(payload.get("phone") || "").trim(),
      email = String(payload.get("email") || "").trim(),
      buyOrLease = String(payload.get("buy_or_lease") || "").trim(),
      customerMessage = String(payload.get("customer_message") || "").trim(),
      now = new Date(),
      boundaries = p.edges
        .filter((edge) => edge.len >= 2)
        .map((edge) => `${r1(edge.len)} m`)
        .join(", "),
      lotLink = `${location.href.split("#")[0]}#lot-${p.id}`,
      subject = `New enquiry - ${enquiryDate(now)} | Lot ${p.id} | ${name}`;

    payload.delete("customer_message");
    payload.delete("buy_or_lease");
    payload.set("access_key", accessKey);
    payload.set("subject", subject);
    payload.set("from_name", "Diggers Rest Business Park Masterplan");
    payload.set("message", customerMessage || "Not provided");
    payload.set("Buy or lease", buyOrLease);
    payload.set("Lot number", `Lot ${p.id}`);
    payload.set("Lot status", STATUS[p.status]);
    payload.set("Lot area", `${fmt(p.area)} m²`);
    payload.set("Lot stage", `Stage ${p.stage}`);
    payload.set("Frontage", frontText(p));
    payload.set("Access", accessText(p));
    payload.set(
      "Overall size",
      `about ${fmt(Math.round(p.w))} m wide x ${fmt(Math.round(p.d))} m deep`,
    );
    payload.set("Boundaries", `about ${boundaries}`);
    payload.set("Size rank", `${ord(p.rank)} largest of ${lots.length}`);
    payload.set("Lot link", lotLink);
    payload.set("Submitted", enquiryDateTime(now));

    const originalLabel = submit.textContent;
    submit.disabled = true;
    submit.setAttribute("aria-busy", "true");
    submit.textContent = "Sending…";
    status.textContent = "Sending your enquiry…";
    try {
      const response = await fetch(ENQUIRY_ENDPOINT, {
          method: "POST",
          body: payload,
        }),
        result = await response.json().catch(() => ({}));
      if (!response.ok || !result.success)
        throw new Error(
          result.message || `Request failed (${response.status})`,
        );
      form.reset();
      status.textContent =
        "Enquiry sent. Thank you — the sales team will contact you.";
      status.classList.add("is-success");
      track("enquiry_submitted", { lot: p.id, status: p.status });
    } catch (error) {
      console.error("Enquiry submission failed", error);
      status.textContent =
        "Sorry, the enquiry could not be sent. Please call 1300 762 532.";
      status.classList.add("is-error");
    } finally {
      submit.disabled = false;
      submit.removeAttribute("aria-busy");
      submit.textContent = originalLabel;
    }
  }
  function drawDetail() {
    const p = st.sel,
      sec = $("#detailSec"),
      d = $("#detail");
    sec.style.display = p ? "block" : "none";
    d.className = p ? "on" : "";
    if (!p) {
      syncRailSelection(null);
      return;
    }
    const subj = encodeURIComponent(`Diggers Rest Business Park, Lot ${p.id}`),
      isHeldOrSold = p.status === "held" || p.status === "sold",
      copyActions = `<button type="button" class="btn" id="copy">Copy lot summary</button>${framed ? "" : '<button type="button" class="btn" id="link">Copy link</button>'}`;
    d.innerHTML = `<div class="head"><h3>Lot ${p.id}</h3><div class="big">${fmt(p.area)} m²</div></div>
    <span class="pill" style="background:${COL[p.status]}">${STATUS[p.status]}</span>
    <dl>
${p.status === "available" ? `<dt>Price</dt><dd>${money(p.price)}</dd><dt>Rate</dt><dd>$${fmt(D.pricePerM2)} per m²</dd>` : `<dt>Status</dt><dd>${STATUS[p.status]}</dd>`}
<dt>Stage</dt><dd>Stage ${p.stage}</dd>
<dt>Frontage</dt><dd>${frontText(p)}</dd>
<dt>Access</dt><dd>${accessText(p)}</dd>
<dt>Overall size</dt><dd>about ${fmt(Math.round(p.w))} m wide x ${fmt(Math.round(p.d))} m deep</dd>
<dt>Boundaries</dt><dd>about ${p.edges
      .filter((e) => e.len >= 2)
      .map((e) => r1(e.len) + " m")
      .join(", ")}</dd>
<dt>Size rank</dt><dd>${ord(p.rank)} largest of ${lots.length}</dd>
    </dl>
    ${isHeldOrSold ? `<div class="acts detail-copy-actions">${framed ? "" : '<button type="button" class="btn" id="link">Copy link</button>'}<button type="button" class="btn" id="copy">Copy lot summary</button></div>` : ""}
    <div class="note">${p.status === "available" ? "Price as per the price list. Confirm price, GST and availability with the sales team. " : ""}Area as per the plan; boundary lengths are approximate. Subject to survey. The building shown is illustrative.</div>
    <div class="acts"><a class="btn pri" id="call" href="tel:1300762532">Call 1300 762 532</a>${isHeldOrSold ? "" : `<a class="btn" id="mail" href="mailto:info@punvec.com.au?subject=${subj}">Email info@punvec.com.au</a>`}</div>
    ${enquiryForm(p)}
    ${isHeldOrSold ? "" : `<div class="acts"><button type="button" class="btn" id="sv">Street view</button>${copyActions}<button type="button" class="btn" id="desel">Close</button></div>`}`;
    $("#call").onclick = () => track("enquire", { lot: p.id, via: "call" });
    $("#enquiryForm").onsubmit = (event) => sendEnquiry(event, p);
    if (!isHeldOrSold) {
      $("#desel").onclick = () => select(null);
      $("#mail").onclick = () => track("enquire", { lot: p.id, via: "email" });
      $("#sv").onclick = () => {
        if (gl3d && scene) lotStreetView(p);
      };
    }
    $("#copy").onclick = (e) => {
      copy(summary(p), e.target, "Copy lot summary");
      track("copy_summary", { lot: p.id });
    };
    if (!framed)
      $("#link").onclick = (e) => {
        copy(
          location.href.split("#")[0] + "#lot-" + p.id,
          e.target,
          "Copy link",
        );
        track("copy_link", { lot: p.id });
      };
    syncRailSelection(p);
  }

  /* ---------- 3D helpers ---------- */
  const canvas = $("#scene"),
    stage = $("#stage");
  let renderer,
    scene,
    camera,
    controls,
    gl3d = typeof THREE !== "undefined";
  if (gl3d) {
    try {
      renderer = new THREE.WebGLRenderer({
        canvas,
        antialias: true,
        alpha: true,
        logarithmicDepthBuffer: true,
      });
    } catch (e) {
      gl3d = false;
    }
  }
  const meshes = [];
  let bldGroup,
    labGroup,
    dimGroup,
    ringGroup,
    padGroup,
    selMesh = null,
    hovMesh = null;
  const lam = (c, o) =>
    new THREE.MeshLambertMaterial(Object.assign({ color: c }, o || {}));
  // physically based surfaces for what should reflect the sky: glass, metal roofs and doors, cars, solar
  const std = (c, o) =>
    new THREE.MeshStandardMaterial(
      Object.assign({ color: c, roughness: 0.6, metalness: 0 }, o || {}),
    );
  // merge simple parts into one geometry with per-vertex colours (cars, trucks): [geometry, position, scale, colour, rotation, taper]
  function mergeParts(parts) {
    const P = [],
      N = [],
      C = [],
      m4 = new THREE.Matrix4(),
      q = new THREE.Quaternion(),
      e = new THREE.Euler();
    parts.forEach(([geo, pos, scl, col, rot, taper]) => {
      const g = geo.index ? geo.toNonIndexed() : geo.clone();
      if (taper) {
        const a = g.attributes.position.array;
        for (let i = 0; i < a.length; i += 3)
          if (a[i + 1] > 0) {
            a[i] = a[i] * taper[0] + (taper[2] || 0);
            a[i + 2] *= taper[1];
          }
        g.computeVertexNormals();
      }
      e.set(...(rot || [0, 0, 0]));
      q.setFromEuler(e);
      m4.compose(new THREE.Vector3(...pos), q, new THREE.Vector3(...scl));
      g.applyMatrix4(m4);
      const c = new THREE.Color(col),
        p = g.attributes.position.array,
        n = g.attributes.normal.array;
      for (let i = 0; i < p.length; i++) {
        P.push(p[i]);
        N.push(n[i]);
      }
      for (let i = 0; i < p.length / 3; i++) C.push(c.r, c.g, c.b);
    });
    const g = new THREE.BufferGeometry();
    g.setAttribute("position", new THREE.Float32BufferAttribute(P, 3));
    g.setAttribute("normal", new THREE.Float32BufferAttribute(N, 3));
    g.setAttribute("color", new THREE.Float32BufferAttribute(C, 3));
    return g;
  }
  const big =
    gl3d &&
    !!renderer &&
    renderer.capabilities.maxTextureSize >= 8192 &&
    innerWidth > 820;
  const K = 1.2; // label scale (Plumpton's site is about this size)

  function shapeOf(poly) {
    const s = new THREE.Shape();
    poly.forEach((p, i) => (i ? s.lineTo(p[0], -p[1]) : s.moveTo(p[0], -p[1])));
    s.closePath();
    return s;
  }
  function flat(poly, y, mat) {
    const g = new THREE.ShapeGeometry(shapeOf(poly));
    g.rotateX(-Math.PI / 2);
    const m = new THREE.Mesh(g, mat);
    m.position.y = y;
    m.receiveShadow = true;
    return m;
  }
  function textCanvas(text, o) {
    const fs = o.px || 64,
      pad = Math.round(fs * (o.bg ? 0.42 : 0.32)),
      c = document.createElement("canvas"),
      x = c.getContext("2d");
    const font = `${o.weight || 600} ${fs}px ${FONT}`;
    x.font = font;
    const w = Math.ceil(x.measureText(text).width) + pad * 2,
      h = Math.round(fs * 1.3);
    c.width = w;
    c.height = h;
    x.font = font;
    x.textBaseline = "middle";
    x.textAlign = "center";
    if (o.bg) {
      x.fillStyle = o.bg;
      x.fillRect(0, 0, w, h);
    }
    if (o.halo) {
      x.lineWidth = fs * 0.16;
      x.strokeStyle = o.halo;
      x.lineJoin = "round";
      x.strokeText(text, w / 2, h / 2 + fs * 0.04);
    }
    x.fillStyle = o.color || "#1F2528";
    x.fillText(text, w / 2, h / 2 + fs * 0.04);
    const t = new THREE.CanvasTexture(c);
    t.anisotropy = 8;
    t.minFilter = THREE.LinearMipmapLinearFilter;
    return { t, ratio: w / h };
  }
  function sprite(text, height, o) {
    const { t, ratio } = textCanvas(text, o);
    const s = new THREE.Sprite(
      new THREE.SpriteMaterial({
        map: t,
        depthTest: o.depthTest !== false,
        transparent: true,
        sizeAttenuation: !o.screen,
      }),
    );
    if (o.screen) {
      s.userData.px = o.screen;
      s.userData.ratio = ratio;
      scaleSprite(s);
    } else s.scale.set(height * ratio, height, 1);
    return s;
  }
  // a lot pin: the number in a rounded tag in the status colour, white rim, soft shadow, a pointer down to the lot
  function pinSprite(text, color, px) {
    const fs = 64,
      h = Math.round(fs * 1.3),
      tw = (() => {
        const c = document.createElement("canvas").getContext("2d");
        c.font = `700 ${fs}px ${FONT}`;
        return c.measureText(text).width;
      })();
    const w = Math.max(h * 1.25, Math.ceil(tw + fs * 0.9)),
      M = 14,
      ptr = 20,
      cw = w + M * 2,
      ch = h + ptr + M * 2;
    const c = document.createElement("canvas");
    c.width = cw;
    c.height = ch;
    const x = c.getContext("2d");
    const shape = () => {
      const r = h / 2,
        x0 = M,
        y0 = M;
      x.beginPath();
      x.moveTo(x0 + r, y0);
      x.lineTo(x0 + w - r, y0);
      x.arc(x0 + w - r, y0 + r, r, -Math.PI / 2, Math.PI / 2);
      x.lineTo(cw / 2 + ptr * 0.7, y0 + h);
      x.lineTo(cw / 2, y0 + h + ptr);
      x.lineTo(cw / 2 - ptr * 0.7, y0 + h);
      x.lineTo(x0 + r, y0 + h);
      x.arc(x0 + r, y0 + r, r, Math.PI / 2, Math.PI * 1.5);
      x.closePath();
    };
    x.save();
    x.shadowColor = "rgba(0,0,0,.38)";
    x.shadowBlur = 12;
    x.shadowOffsetY = 3;
    shape();
    x.fillStyle = color;
    x.fill();
    x.restore();
    shape();
    x.lineWidth = 6;
    x.strokeStyle = "#ffffff";
    x.stroke();
    x.font = `700 ${fs}px ${FONT}`;
    x.textAlign = "center";
    x.textBaseline = "middle";
    x.fillStyle = "#ffffff";
    x.fillText(text, cw / 2, M + h / 2 + fs * 0.04);
    const t = new THREE.CanvasTexture(c);
    t.anisotropy = 8;
    t.minFilter = THREE.LinearMipmapLinearFilter;
    const s = new THREE.Sprite(
      new THREE.SpriteMaterial({
        map: t,
        transparent: true,
        sizeAttenuation: false,
        depthTest: true,
      }),
    );
    s.center.set(0.5, M / ch);
    s.userData.px = (px * ch) / h;
    s.userData.ratio = cw / ch;
    scaleSprite(s);
    return s;
  }
  // labels keep the same size on screen at any zoom (px tall)
  function scaleSprite(s) {
    if (!camera) return;
    const k =
      2 /
      (Math.max(1, stage.clientHeight) * camera.projectionMatrix.elements[5]);
    s.scale.set(s.userData.px * k * s.userData.ratio, s.userData.px * k, 1);
  }
  function scaleLabels() {
    [labGroup, dimGroup].forEach(
      (g) =>
        g &&
        g.children.forEach((s) => {
          if (s.userData.px) scaleSprite(s);
        }),
    );
  }
  function groundText(text, x, z, ang, height, o) {
    const { t, ratio } = textCanvas(text, o);
    const g = new THREE.PlaneGeometry(height * ratio, height);
    g.rotateX(-Math.PI / 2);
    const m = new THREE.Mesh(
      g,
      new THREE.MeshBasicMaterial({
        map: t,
        transparent: true,
        depthWrite: false,
      }),
    );
    m.position.set(x, o.y || 0.4, z);
    m.rotation.y = -ang;
    m.renderOrder = 6;
    return m;
  }
  function canvasTex(w, h, draw) {
    const c = document.createElement("canvas");
    c.width = w;
    c.height = h;
    draw(c.getContext("2d"), w, h);
    const t = new THREE.CanvasTexture(c);
    t.wrapS = t.wrapT = THREE.RepeatWrapping;
    t.anisotropy = 8;
    return t;
  }
  function loadImg(src) {
    return new Promise((res) => {
      const i = new Image();
      i.onload = () => res(i);
      i.onerror = () => res(null);
      i.src = src;
    });
  }

  // Geometry builder: quads in world space with per-vertex colour and UVs in metres, merged per material per lot.
  class GB {
    constructor() {
      this.p = [];
      this.n = [];
      this.uv = [];
      this.c = [];
    }
    // a, b, c, d: [x,y,z] corners in order; nrm: intended outward normal; uv: 4 pairs; col: THREE.Color or null
    quad(a, b, c, d, nrm, uv, col) {
      const e1 = [b[0] - a[0], b[1] - a[1], b[2] - a[2]],
        e2 = [c[0] - a[0], c[1] - a[1], c[2] - a[2]];
      const cr = [
        e1[1] * e2[2] - e1[2] * e2[1],
        e1[2] * e2[0] - e1[0] * e2[2],
        e1[0] * e2[1] - e1[1] * e2[0],
      ];
      let V = [a, b, c, d],
        U = uv || [
          [0, 0],
          [1, 0],
          [1, 1],
          [0, 1],
        ];
      if (cr[0] * nrm[0] + cr[1] * nrm[1] + cr[2] * nrm[2] < 0) {
        V = [a, d, c, b];
        U = [U[0], U[3], U[2], U[1]];
      }
      const cc = col || WHITE;
      [0, 1, 2, 0, 2, 3].forEach((i) => {
        this.p.push(...V[i]);
        this.n.push(...nrm);
        this.uv.push(...U[i]);
        this.c.push(cc.r, cc.g, cc.b);
      });
    }
    // an oriented box in a lot's frame: s along the frontage, t into the lot, y up. faces: which sides to emit
    box(F, s0, s1, t0, t1, y0, y1, col, o) {
      o = o || {};
      const T = o.tile || [1, 1],
        faces = o.faces || "tbsSfF";
      const p = (s, t, y) => {
        const q = F.P(s, t);
        return [q[0], y, q[1]];
      };
      const U = F.u,
        Vv = F.v,
        up = [0, 1, 0];
      const ws = s1 - s0,
        wt = t1 - t0,
        h = y1 - y0,
        uvW = (len) => [
          [0, y0 / T[1]],
          [len / T[0], y0 / T[1]],
          [len / T[0], y1 / T[1]],
          [0, y1 / T[1]],
        ];
      if (faces.includes("t"))
        this.quad(
          p(s0, t0, y1),
          p(s1, t0, y1),
          p(s1, t1, y1),
          p(s0, t1, y1),
          up,
          o.topUV || [
            [0, 0],
            [ws / T[0], 0],
            [ws / T[0], wt / T[0]],
            [0, wt / T[0]],
          ],
          col,
        );
      if (faces.includes("f"))
        this.quad(
          p(s0, t0, y0),
          p(s1, t0, y0),
          p(s1, t0, y1),
          p(s0, t0, y1),
          [-Vv[0], 0, -Vv[1]],
          uvW(ws),
          col,
        ); // front (t0)
      if (faces.includes("F"))
        this.quad(
          p(s1, t1, y0),
          p(s0, t1, y0),
          p(s0, t1, y1),
          p(s1, t1, y1),
          [Vv[0], 0, Vv[1]],
          uvW(ws),
          col,
        ); // back (t1)
      if (faces.includes("s"))
        this.quad(
          p(s0, t1, y0),
          p(s0, t0, y0),
          p(s0, t0, y1),
          p(s0, t1, y1),
          [-U[0], 0, -U[1]],
          uvW(wt),
          col,
        ); // side s0
      if (faces.includes("S"))
        this.quad(
          p(s1, t0, y0),
          p(s1, t1, y0),
          p(s1, t1, y1),
          p(s1, t0, y1),
          [U[0], 0, U[1]],
          uvW(wt),
          col,
        ); // side s1
      if (faces.includes("b"))
        this.quad(
          p(s0, t0, y0),
          p(s0, t1, y0),
          p(s1, t1, y0),
          p(s1, t0, y0),
          [0, -1, 0],
          null,
          col,
        );
    }
    // a flat rectangle on one face of the building, pushed out by `off` (doors, glazing, signs)
    panel(F, face, a0, a1, y0, y1, plane, off, col, tile) {
      const p = (s, t, y) => {
        const q = F.P(s, t);
        return [q[0], y, q[1]];
      };
      const T = tile || [a1 - a0, y1 - y0],
        uv = [
          [0, 0],
          [(a1 - a0) / T[0], 0],
          [(a1 - a0) / T[0], (y1 - y0) / T[1]],
          [0, (y1 - y0) / T[1]],
        ];
      if (face === "t0") {
        const t = plane - off;
        this.quad(
          p(a0, t, y0),
          p(a1, t, y0),
          p(a1, t, y1),
          p(a0, t, y1),
          [-F.v[0], 0, -F.v[1]],
          uv,
          col,
        );
      }
      if (face === "t1") {
        const t = plane + off;
        this.quad(
          p(a1, t, y0),
          p(a0, t, y0),
          p(a0, t, y1),
          p(a1, t, y1),
          [F.v[0], 0, F.v[1]],
          uv,
          col,
        );
      }
      if (face === "s0") {
        const s = plane - off;
        this.quad(
          p(s, a1, y0),
          p(s, a0, y0),
          p(s, a0, y1),
          p(s, a1, y1),
          [-F.u[0], 0, -F.u[1]],
          uv,
          col,
        );
      }
      if (face === "s1") {
        const s = plane + off;
        this.quad(
          p(s, a0, y0),
          p(s, a1, y0),
          p(s, a1, y1),
          p(s, a0, y1),
          [F.u[0], 0, F.u[1]],
          uv,
          col,
        );
      }
    }
    mesh(mat) {
      if (!this.p.length) return null;
      const g = new THREE.BufferGeometry();
      g.setAttribute("position", new THREE.Float32BufferAttribute(this.p, 3));
      g.setAttribute("normal", new THREE.Float32BufferAttribute(this.n, 3));
      g.setAttribute("uv", new THREE.Float32BufferAttribute(this.uv, 2));
      g.setAttribute("color", new THREE.Float32BufferAttribute(this.c, 3));
      const m = new THREE.Mesh(g, mat);
      m.castShadow = m.receiveShadow = true;
      return m;
    }
  }
  const WHITE = new THREE.Color(1, 1, 1);
  const tcol = (c) => new THREE.Color(c);

  /* ---------- ground canvases ---------- */
  // context: open paddock, neighbouring subdivision line work, License Road (traced), Vineyard Road and Diggers Rest-
  // Coimadai Road (measured from the plan's kerb and pavement lines), both roundabouts. Estate: roads, verges,
  // reserves and each lot's illustrative site works, drawn at about 15 cm per pixel.
  const CX0 = -720,
    CZ0 = -540,
    CW = 1440,
    CH = 1040;
  const EX0 = -300,
    EZ0 = -236,
    EW = 612,
    EH = 424;
  const GROUND = "#d6cfb6";
  function drawer(x, X0, Z0, S) {
    x.setTransform(S, 0, 0, S, -X0 * S, -Z0 * S);
    const path = (pts, close) => {
      x.beginPath();
      pts.forEach((p, i) => (i ? x.lineTo(p[0], p[1]) : x.moveTo(p[0], p[1])));
      if (close) x.closePath();
    };
    const stroke = (w, col, dash) => {
      x.lineWidth = w;
      x.strokeStyle = col;
      x.lineJoin = "round";
      x.lineCap = dash ? "butt" : "round";
      x.setLineDash(dash || []);
      x.stroke();
      x.setLineDash([]);
    };
    const fill = (col, rule) => {
      x.fillStyle = col;
      x.fill(rule || "nonzero");
    };
    return { path, stroke, fill };
  }
  const ZL = (X) => -139 - 0.1707 * (X + 241); // License Road, approximately (context only)
  const coimZ = (X) => D.context.coimadai.z0 + D.context.coimadai.slope * X;

  function makeContext(ctxImg) {
    const N = big ? 4096 : 2048,
      c = document.createElement("canvas");
    c.width = N;
    c.height = Math.round((N * CH) / CW);
    const S = N / CW,
      x = c.getContext("2d"),
      R = rng(11),
      { path, stroke, fill } = drawer(x, CX0, CZ0, S);
    const blob = (cx, cz, r, col) => {
      const g = x.createRadialGradient(cx, cz, 0, cx, cz, r);
      g.addColorStop(0, col + "b0");
      g.addColorStop(1, col + "00");
      x.fillStyle = g;
      x.fillRect(cx - r, cz - r, 2 * r, 2 * r);
    };
    const speckle = (n, x0, z0, w, h, dark, light, rmax) => {
      for (let i = 0; i < n; i++) {
        const cx = x0 + R() * w,
          cz = z0 + R() * h,
          r = 0.6 + R() * rmax;
        x.fillStyle = R() < 0.5 ? dark : light;
        x.beginPath();
        x.ellipse(cx, cz, r, r * (0.5 + R() * 0.6), R() * 3, 0, 7);
        x.fill();
      }
    };
    x.fillStyle = GROUND;
    x.fillRect(CX0, CZ0, CW, CH);
    const tints = [
      "#cdc8a6",
      "#ddd6be",
      "#c6c6a1",
      "#dad1b2",
      "#c2c39d",
      "#d3caa9",
    ];
    for (let i = 0; i < 70; i++)
      blob(
        CX0 + R() * CW,
        CZ0 + R() * CH,
        40 + R() * 120,
        tints[i % tints.length],
      );
    speckle(
      big ? 16000 : 7000,
      CX0,
      CZ0,
      CW,
      CH,
      "rgba(110,104,72,.07)",
      "rgba(255,253,240,.09)",
      3,
    );

    // neighbouring residential land: soft lawn under the plan's lot lines (illustrative: no houses are modelled)
    const hull = (pts) => {
      pts = pts.slice().sort((a, b) => a[0] - b[0] || a[1] - b[1]);
      const cr = (o, a, b) =>
        (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0]);
      const lo = [],
        up = [];
      pts.forEach((p) => {
        while (
          lo.length > 1 &&
          cr(lo[lo.length - 2], lo[lo.length - 1], p) <= 0
        )
          lo.pop();
        lo.push(p);
      });
      pts
        .slice()
        .reverse()
        .forEach((p) => {
          while (
            up.length > 1 &&
            cr(up[up.length - 2], up[up.length - 1], p) <= 0
          )
            up.pop();
          up.push(p);
        });
      return lo.slice(0, -1).concat(up.slice(0, -1));
    };
    const all = D.resLines.flat(),
      north = hull(all.filter((p) => p[0] < 200)),
      east = hull(all.filter((p) => p[0] >= 200));
    [north, east].forEach((h) => {
      if (h.length < 3) return;
      path(h, true);
      fill("#cfd4bd");
    });
    // (the traced streets, License Road and the roads below are drawn as geometry in contextRoads(), so they stay sharp up close)
    if (!D.ctxRoads)
      D.resLines.forEach((l) => {
        path(l);
        stroke(0.4, "rgba(84,92,94,.45)");
      }); // v3.0: ribbons in contextRoads()

    // Vineyard Road, the roundabouts and their arms, Diggers Rest-Coimadai Road (indicative cross-sections)
    const ASPH = "#5f666b",
      VERGE = "#c3cba6",
      KERB = "#d2d0c7";
    const vy = D.context.vineyard,
      vw = D.context.vineyardW,
      rbN = D.context.rbN,
      rbS = D.context.rbS;
    const coim = [
      [CX0 - 20, coimZ(CX0 - 20)],
      [rbS.c[0] - rbS.outer + 2, coimZ(rbS.c[0] - rbS.outer + 2)],
    ];
    const arms = [...D.context.rbNArms, ...D.context.rbSArms];
    [[vy, vw], ...arms.map((a) => [a, 9])].forEach(([l, w]) => {
      path(l);
      stroke(w + 16, VERGE);
    });
    path(coim);
    stroke(26, VERGE);
    [rbN, rbS].forEach((r) => {
      x.beginPath();
      x.arc(r.c[0], r.c[1], r.outer + 6, 0, 7);
      fill(VERGE);
    });
    path(coim);
    stroke(11.5, "#bfb79d"); // gravel shoulders
    // soft fade into open paddock at the canvas edges
    const F = 120,
      fade = (x0, z0, x1, z1, rx, rz, rw, rh) => {
        const g = x.createLinearGradient(x0, z0, x1, z1);
        g.addColorStop(0, GROUND);
        g.addColorStop(1, GROUND + "00");
        x.fillStyle = g;
        x.fillRect(rx, rz, rw, rh);
      };
    fade(CX0, 0, CX0 + F, 0, CX0, CZ0, F, CH);
    fade(CX0 + CW, 0, CX0 + CW - F, 0, CX0 + CW - F, CZ0, F, CH);
    fade(0, CZ0, 0, CZ0 + F, CX0, CZ0, CW, F);
    fade(0, CZ0 + CH, 0, CZ0 + CH - F, CX0, CZ0 + CH - F, CW, F);
    const t = new THREE.CanvasTexture(c);
    t.anisotropy = renderer.capabilities.getMaxAnisotropy();
    t.minFilter = THREE.LinearMipmapLinearFilter;
    return t;
  }

  /* ---------- v3.3: License Road along lots 140-151, from the plan's road linework (grey) ----------
   Measured out from the lot boundary: footpath 0-1.56 m, nature strip to the kerb (4.85-5.45 m), then a 1.55 m strip at road
   level up to the painted lines at 7.0, 7.3 and 7.75 m (the plan draws a bicycle symbol at its ends; where it stops, the kerb
   runs at 7.0-7.75 m). Also the two junctions into the estate (kerb returns and splitter islands), one crossover apron per lot,
   and the eastbound lane past lot 151 into the slip lane for Vineyard Road. Positions from the plan; finishes illustrative. */
  const LIC = D.license
    ? (() => {
        const B = D.license.B,
          cum = [0];
        for (let i = 1; i < B.length; i++)
          cum.push(
            cum[i - 1] +
              Math.hypot(B[i][0] - B[i - 1][0], B[i][1] - B[i - 1][1]),
          );
        const seg = (t) => {
          let i = 0;
          while (i < B.length - 2 && t > cum[i + 1]) i++;
          return i;
        };
        const nrmOf = (i) => {
          const a = B[i],
            b = B[i + 1],
            L = cum[i + 1] - cum[i];
          return [(b[1] - a[1]) / L, -(b[0] - a[0]) / L];
        }; // unit normal towards the road
        // the point t metres along the boundary (from lot 140's west corner) and d metres out from it
        const at = (t, d) => {
          const i = seg(t),
            a = B[i],
            b = B[i + 1],
            s = (t - cum[i]) / (cum[i + 1] - cum[i]),
            n = nrmOf(i);
          return [
            a[0] + (b[0] - a[0]) * s + n[0] * d,
            a[1] + (b[1] - a[1]) * s + n[1] * d,
          ];
        };
        // a line d metres out, from t0 to t1, mitred at the boundary's corners (lots 149-151 are on a curve)
        const off = (t0, t1, d) => {
          const out = [at(t0, d)];
          for (let i = 1; i < B.length - 1; i++) {
            if (cum[i] <= t0 || cum[i] >= t1) continue;
            const a = nrmOf(i - 1),
              b = nrmOf(i);
            let mx = a[0] + b[0],
              mz = a[1] + b[1];
            const L = Math.hypot(mx, mz);
            mx /= L;
            mz /= L;
            const c = mx * b[0] + mz * b[1];
            out.push([B[i][0] + (mx / c) * d, B[i][1] + (mz / c) * d]);
          }
          out.push(at(t1, d));
          return out;
        };
        const toT = (p) => {
          let best = null;
          for (let i = 0; i < B.length - 1; i++) {
            const a = B[i],
              b = B[i + 1],
              L = cum[i + 1] - cum[i],
              u = [(b[0] - a[0]) / L, (b[1] - a[1]) / L],
              s = Math.max(
                0,
                Math.min(L, (p[0] - a[0]) * u[0] + (p[1] - a[1]) * u[1]),
              ),
              e = Math.hypot(p[0] - a[0] - u[0] * s, p[1] - a[1] - u[1] * s);
            if (!best || e < best[0]) best = [e, cum[i] + s];
          }
          return best;
        };
        // each lot's plan crossover on License Road, as t
        const xs = [];
        D.lots.forEach((l) =>
          lotXos(l).forEach((x) => {
            if (x.internal >= 0.5) return;
            const r = toT(x.p);
            if (r[0] < 0.5) xs.push(r[1]);
          }),
        );
        const inBand = (t) => D.license.bands.some(([a, b]) => t > a && t < b);
        return Object.assign(
          { at, off, toT, xs, inBand, end: cum[cum.length - 1] },
          D.license,
        );
      })()
    : null;
  function licenseRoad(grp, grassT) {
    if (!LIC) return;
    const Y = 0.06,
      mats = {},
      V = (p) => new THREE.Vector2(p[0], -p[1]);
    const mat = (c) =>
      mats[c] ||
      (mats[c] =
        c === "grass"
          ? lam(0xffffff, { map: grassT, depthWrite: false })
          : lam(c, { depthWrite: false }));
    const add = (polys, c, ord) => {
      if (!polys.length) return;
      const g = new THREE.ShapeGeometry(
        polys.map((p) => new THREE.Shape(p.map(V))),
        1,
      ).rotateX(-Math.PI / 2);
      const m = new THREE.Mesh(g, mat(c));
      m.position.y = Y;
      m.renderOrder = ord;
      m.receiveShadow = true;
      grp.add(m);
    };
    const { at, off, xs, inBand, end, bands, mouths, junctions, slip } = LIC,
      r = 0.775,
      A = (pts) => pts.map(([t, d]) => at(t, d));
    const ASPH = "#5f666b",
      KERB = "#d2d0c7",
      FOOT = "#c4c1b8",
      CONC = "#d9d6cc",
      LINE = "#f2f1ea";
    const strip = (t0, t1, d0, d1) =>
      off(t0, t1, d0).concat(off(t0, t1, d1).reverse());
    const runs = [];
    let s0 = 4.7;
    mouths.forEach(([a, b]) => {
      runs.push([s0, a]);
      s0 = b;
    });
    runs.push([s0, end]); // the frontage outside the junction mouths
    const kerbRuns = [];
    runs.forEach(([a, b]) => {
      let s = a;
      bands
        .filter(([p, q]) => q > a && p < b)
        .forEach(([p, q]) => {
          if (p > s) kerbRuns.push([s, p]);
          s = q;
        });
      if (b > s) kerbRuns.push([s, b]);
    });
    // a polyline offset sideways (side +1: towards the road, as for the boundary), and a ribbon w wide from it
    const nrm = (p, q) => {
      const dx = q[0] - p[0],
        dz = q[1] - p[1],
        L = Math.hypot(dx, dz) || 1;
      return [dz / L, -dx / L];
    };
    const shift = (pts, o) =>
      pts.map((p, i) => {
        const a = i ? nrm(pts[i - 1], p) : null,
          b = i < pts.length - 1 ? nrm(p, pts[i + 1]) : null;
        let m = a && b ? [a[0] + b[0], a[1] + b[1]] : a || b;
        const L = Math.hypot(m[0], m[1]);
        m = [m[0] / L, m[1] / L];
        const c = a && b ? Math.max(0.5, m[0] * b[0] + m[1] * b[1]) : 1;
        return [p[0] + (m[0] / c) * o, p[1] + (m[1] / c) * o];
      });
    const ribbon = (pts, w, side) => pts.concat(shift(pts, w * side).reverse());
    const cap = (tc, dc, rr, a0, a1, n) => {
      const out = [];
      for (let k = 0; k <= n; k++) {
        const a = a0 + ((a1 - a0) * k) / n;
        out.push([tc + rr * Math.cos(a), dc + rr * Math.sin(a)]);
      }
      return out;
    };
    // nature strip: boundary to the kerb, and the corners of each junction mouth
    add(
      runs
        .map(([a, b]) => strip(a, b, 0, 7.0))
        .concat(mouths.map(([a, b]) => strip(a, b, 0, 7.75))),
      "grass",
      1.12,
    );
    // footpath (0.05-1.56 m), ending at the kerb returns as drawn
    add(
      LIC.foot.map(([a0, a1, b0, b1]) =>
        off(a0, b0, 0.05).concat(off(a1, b1, 1.56).reverse()),
      ),
      FOOT,
      1.16,
    );
    // crossovers: a 9 m box across the footpath, the driveway across the nature strip (5.9 m widening to 7.1 m) and the layback in the kerb
    add(
      xs.map((tc) => {
        const kb = inBand(tc) ? 4.85 : 7.0,
          kl = kb + 0.6;
        return A([
          [tc - 4.5, 0.05],
          [tc + 4.5, 0.05],
          [tc + 4.5, 1.56],
          [tc + 2.95, 1.56],
          [tc + 3.6, kb],
          [tc + 3.6, kl],
          [tc - 3.6, kl],
          [tc - 3.6, kb],
          [tc - 2.95, 1.56],
          [tc - 4.5, 1.56],
        ]);
      }),
      CONC,
      1.18,
    );
    // road surface: the 1.55 m strip (rounded ends), the edge of the carriageway, the two junctions, and the lane past lot 151 into the slip lane
    const asph = bands.map(([a, b]) =>
      off(a + r, b - r, 5.45).concat(
        A(cap(b - r, 6.225, r, -Math.PI / 2, Math.PI / 2, 10)).slice(1, -1),
        off(a + r, b - r, 7.0).reverse(),
        A(cap(a + r, 6.225, r, Math.PI / 2, (3 * Math.PI) / 2, 10)).slice(
          1,
          -1,
        ),
      ),
    );
    runs.forEach(([a, b]) => asph.push(strip(a, b, 7.0, 9.5)));
    junctions.forEach((j) => {
      const L0 = j.lipL[j.lipL.length - 1][0],
        R0 = j.lipR[j.lipR.length - 1][0];
      asph.push(
        A(
          j.lipL.concat(
            [
              [L0, 9.5],
              [R0, 9.5],
            ],
            j.lipR.slice().reverse(),
          ),
        ),
      );
    });
    const lip = off(415, 426.2, 7.62).concat(slip);
    asph.push(ribbon(lip, 4.5, 1));
    add(asph, ASPH, 1.2);
    // kerbs: along the strip and round its ends, where it stops (7.0-7.75 m), the junction returns and the slip lane
    const kerbs = bands.map(([a, b]) => strip(a + r, b - r, 4.85, 5.45));
    bands.forEach(([a, b]) =>
      [
        [b - r, -Math.PI / 2, Math.PI / 2],
        [a + r, Math.PI / 2, (3 * Math.PI) / 2],
      ].forEach(([tc, a0, a1]) =>
        kerbs.push(
          A(
            cap(tc, 6.225, r + 0.6, a0, a1, 10).concat(
              cap(tc, 6.225, r, a1, a0, 10),
            ),
          ),
        ),
      ),
    );
    kerbRuns.forEach(([a, b]) => {
      const e = Math.min(b, 419.8);
      if (e > a) kerbs.push(strip(a, e, 7.0, 7.75));
      if (b > 419.8) kerbs.push(strip(Math.max(a, 419.8), b, 7.0, 7.62));
    });
    junctions.forEach((j) => {
      kerbs.push(ribbon(A(j.lipL), 0.6, 1));
      kerbs.push(ribbon(A(j.lipR), 0.6, -1));
    });
    kerbs.push(ribbon(off(419.8, 426.2, 7.62).concat(slip), 0.6, -1));
    add(kerbs, KERB, 1.25);
    // splitter islands in the junction mouths (1 m wide, rounded ends)
    add(
      junctions.map((j) => {
        const [ta, tb, d0, d1] = j.island,
          tc = (ta + tb) / 2,
          rr = (tb - ta) / 2;
        return A(
          cap(tc, d1, rr, 0, Math.PI, 8).concat(
            cap(tc, d0, rr, Math.PI, 2 * Math.PI, 8),
          ),
        );
      }),
      CONC,
      1.28,
    );
    // painted lines along the strip, as drawn
    add(
      [].concat(
        ...bands.map(([a, b]) =>
          [7.0, 7.3, 7.75].map((d) => strip(a + r, b - r, d - 0.06, d + 0.06)),
        ),
      ),
      LINE,
      1.3,
    );
  }
  // trees for the License Road nature strip (lots 140-151): every 12 m, 3.2 m out from the boundary, kept off crossovers and junctions (illustrative)
  function licenseTrees(R) {
    const out = [];
    if (!LIC) return out;
    for (let t = 8; t < LIC.end - 2; t += 12) {
      if (
        LIC.xs.some((c) => Math.abs(t - c) < 7) ||
        LIC.mouths.some(([a, b]) => t > a - 4 && t < b + 4)
      )
        continue;
      const p = LIC.at(t, 3.2);
      out.push([p[0], p[1], 0.75 + R() * 0.18, 0, -1]);
    }
    return out;
  }

  // Roads outside the estate as real geometry (flat ribbons, discs and dashes just above the ground) instead of paint on the
  // ground image: their edges and markings stay sharp at any zoom and don't shimmer. Roads that run off the plan continue on.
  function contextRoads(ctxImg) {
    const grp = new THREE.Group(),
      Y = 0.03,
      mats = {},
      ASPH = "#5f666b",
      KERB = "#d2d0c7",
      LINE = "#f2f1ea";
    const add = (geo, col, ord) => {
      const m = new THREE.Mesh(
        geo,
        mats[col] || (mats[col] = lam(col, { depthWrite: false })),
      );
      m.position.y = Y;
      m.renderOrder = ord;
      m.receiveShadow = true;
      grp.add(m);
    };
    const geom = (P, I) => {
      const g = new THREE.BufferGeometry();
      g.setAttribute("position", new THREE.Float32BufferAttribute(P, 3));
      g.setAttribute(
        "normal",
        new THREE.Float32BufferAttribute(
          P.map((_, k) => (k % 3 === 1 ? 1 : 0)),
          3,
        ),
      );
      g.setIndex(I);
      return g;
    };
    const nrm = (p, q) => {
      const dx = q[0] - p[0],
        dz = q[1] - p[1],
        L = Math.hypot(dx, dz) || 1;
      return [-dz / L, dx / L];
    };
    // a strip of width w along a polyline, mitred at the bends (wound to face up)
    const strip = (pts, w, P, I) => {
      const h = w / 2,
        n = pts.length,
        b0 = P.length / 3;
      for (let i = 0; i < n; i++) {
        let m;
        if (i === 0) m = nrm(pts[0], pts[1]);
        else if (i === n - 1) m = nrm(pts[n - 2], pts[n - 1]);
        else {
          const a = nrm(pts[i - 1], pts[i]),
            b = nrm(pts[i], pts[i + 1]);
          let mx = a[0] + b[0],
            mz = a[1] + b[1];
          const L = Math.hypot(mx, mz) || 1;
          mx /= L;
          mz /= L;
          const c = Math.max(0.4, mx * a[0] + mz * a[1]);
          m = [mx / c, mz / c];
        }
        P.push(
          pts[i][0] + m[0] * h,
          0,
          pts[i][1] + m[1] * h,
          pts[i][0] - m[0] * h,
          0,
          pts[i][1] - m[1] * h,
        );
        if (i) {
          const k = b0 + (i - 1) * 2;
          I.push(k, k + 2, k + 1, k + 1, k + 2, k + 3);
        }
      }
    };
    const disc = (c, r) =>
      new THREE.CircleGeometry(r, 72)
        .rotateX(-Math.PI / 2)
        .translate(c[0], 0, c[1]);
    // a road that reaches the edge of the plan carries straight on (into the haze); one that stops short gets a rounded end
    const near = (p) =>
      p[0] < CX0 + 130 ||
      p[0] > CX0 + CW - 130 ||
      p[1] < CZ0 + 130 ||
      p[1] > CZ0 + CH - 130;
    const on = (pts) => {
      pts = pts.slice();
      const n = pts.length,
        run = (a, b) => {
          const dx = b[0] - a[0],
            dz = b[1] - a[1],
            L = Math.hypot(dx, dz) || 1;
          return [b[0] + (dx / L) * 2500, b[1] + (dz / L) * 2500];
        };
      const e0 = near(pts[0]),
        e1 = near(pts[n - 1]);
      if (e0) pts.unshift(run(pts[1], pts[0]));
      if (e1) pts.push(run(pts[n - 2], pts[n - 1]));
      return {
        pts,
        caps: [!e0 && pts[0], !e1 && pts[pts.length - 1]].filter(Boolean),
      };
    };
    const road = (raw, w, kerb) => {
      const { pts, caps } = on(raw),
        P = [],
        I = [],
        K = [],
        KI = [];
      strip(pts, w, P, I);
      add(geom(P, I), ASPH, 0.3);
      caps.forEach((c) => add(disc(c, w / 2), ASPH, 0.3));
      if (kerb) {
        strip(pts, w + 0.8, K, KI);
        add(geom(K, KI), KERB, 0.2);
        caps.forEach((c) => add(disc(c, w / 2 + 0.4), KERB, 0.2));
      }
      return pts;
    };
    // dashes (on, off in metres) along a polyline, w wide
    const dashes = (pts, w, onL, off, P, I) => {
      let s = 0,
        next = 3;
      for (let i = 1; i < pts.length; i++) {
        const a = pts[i - 1],
          b = pts[i],
          L = Math.hypot(b[0] - a[0], b[1] - a[1]);
        while (next + onL <= s + L) {
          const t0 = (next - s) / L,
            t1 = (next + onL - s) / L;
          strip(
            [
              [a[0] + (b[0] - a[0]) * t0, a[1] + (b[1] - a[1]) * t0],
              [a[0] + (b[0] - a[0]) * t1, a[1] + (b[1] - a[1]) * t1],
            ],
            w,
            P,
            I,
          );
          next += onL + off;
        }
        if (next < s + L && next + onL > s + L) next = s + L;
        s += L;
      }
    };
    const vy = D.context.vineyard,
      vw = D.context.vineyardW,
      rbN = D.context.rbN,
      rbS = D.context.rbS,
      arms = [...D.context.rbNArms, ...D.context.rbSArms];
    const coim = [
      [CX0 - 20, coimZ(CX0 - 20)],
      [rbS.c[0] - rbS.outer + 2, coimZ(rbS.c[0] - rbS.outer + 2)],
    ];
    // License Road west of the traced section: two carriageways
    const lr = (z0, X) => z0 + (X + 240) * -0.2025;
    [
      [-138.5, 4],
      [-127.3, 4.4],
    ].forEach(([z0, w]) =>
      road(
        [
          [-236, lr(z0, -236)],
          [-560, lr(z0, -560)],
        ],
        w,
        true,
      ),
    );
    const DP = [],
      DI = [];
    [[vy, vw], ...arms.map((a) => [a, 9])].forEach(([l, w]) => {
      const pts = road(l, w, true);
      dashes(pts, 0.15, 3, 6, DP, DI);
    });
    const cp = road(coim, 9, false);
    dashes(cp, 0.15, 3, 9, DP, DI);
    [-3.6, 3.6].forEach((o) => {
      const E = [],
        EI = [];
      strip(
        cp.map((p) => [p[0], p[1] + o]),
        0.15,
        E,
        EI,
      );
      add(geom(E, EI), LINE, 0.5);
    });
    add(geom(DP, DI), LINE, 0.5);
    [rbN, rbS].forEach((r) => {
      add(disc(r.c, r.outer + 0.4), KERB, 0.2);
      add(disc(r.c, r.outer), ASPH, 0.3);
      add(disc(r.c, r.island), "#c9bfae", 0.35);
      add(disc(r.c, r.island - 3), "#d9d6cc", 0.36);
      add(disc(r.c, r.island - 3.4), "#9fb986", 0.37);
    });
    // v3.0: the traced streets (License Road and the subdivision north and east) as vector shapes with a light kerb line,
    // and the neighbouring lot lines as thin ribbons: sharp and smooth at any zoom (they were an image cut-out and a soft line)
    if (D.ctxRoads) {
      const dec = (r) => {
        const out = [];
        let x = 0,
          z = 0;
        for (let k = 0; k < r.length; k += 2) {
          x += r[k];
          z += r[k + 1];
          out.push([x / 100, z / 100]);
        }
        return out;
      };
      const V = (p) => new THREE.Vector2(p[0], -p[1]),
        rings = D.ctxRoads.map((g) => g.map(dec));
      const shapes = rings.map((g) => {
        const s = new THREE.Shape(g[0].map(V));
        g.slice(1).forEach((h) => s.holes.push(new THREE.Path(h.map(V))));
        return s;
      });
      add(new THREE.ShapeGeometry(shapes, 1).rotateX(-Math.PI / 2), ASPH, 0.3);
      // kerb lines along every edge except where the shapes were cut at the edge of the traced area
      const onCut = (p) =>
        Math.abs(p[0] - 205) < 0.4 ||
        Math.abs(p[0] - 328) < 0.4 ||
        Math.abs(p[1] - 30) < 0.4 ||
        Math.abs(p[1] - (ZL(p[0]) + 16)) < 0.4 ||
        p[0] < CX0 + 0.5 ||
        p[0] > CX0 + CW - 0.5 ||
        p[1] < CZ0 + 0.5;
      const KP = [],
        KK = [];
      rings.flat().forEach((R) => {
        let run = [];
        for (let i = 0; i <= R.length; i++) {
          const p = R[i % R.length],
            q = R[(i + 1) % R.length];
          if (i < R.length && !(onCut(p) && onCut(q))) {
            if (!run.length) run.push(p);
            run.push(q);
          } else {
            if (run.length > 1) strip(run, 0.3, KP, KK);
            run = [];
          }
        }
      });
      add(geom(KP, KK), KERB, 0.32);
      const LP = [],
        LI = [];
      D.resLines.forEach((l) => strip(l, 0.3, LP, LI));
      add(geom(LP, LI), "#989e92", 0.1);
    } else if (ctxImg) {
      const r = D.rasters.context,
        c = document.createElement("canvas");
      c.width = r.w;
      c.height = r.h;
      const x = c.getContext("2d");
      x.setTransform(1 / r.mpp, 0, 0, 1 / r.mpp, -r.x0 / r.mpp, -r.z0 / r.mpp);
      x.beginPath();
      x.moveTo(CX0, CZ0);
      x.lineTo(205, CZ0);
      x.lineTo(205, ZL(205) + 16);
      x.lineTo(CX0, ZL(CX0) + 16);
      x.closePath();
      x.moveTo(328, CZ0);
      x.lineTo(CX0 + CW, CZ0);
      x.lineTo(CX0 + CW, 30);
      x.lineTo(328, 30);
      x.closePath();
      x.clip();
      x.setTransform(1, 0, 0, 1, 0, 0);
      x.drawImage(ctxImg, 0, 0);
      const t = new THREE.CanvasTexture(c);
      t.anisotropy = renderer.capabilities.getMaxAnisotropy();
      t.minFilter = THREE.LinearMipmapLinearFilter;
      const mt = lam(0xffffff, {
        map: t,
        alphaTest: 0.5,
        depthWrite: false,
      });
      // the page canvas is see-through, so a kept fragment must write full alpha or the page shows through its soft edge
      mt.onBeforeCompile = (s) => {
        s.fragmentShader = s.fragmentShader.replace(
          "#include <dithering_fragment>",
          "#include <dithering_fragment>\n  gl_FragColor.a = 1.0;",
        );
      };
      const m = new THREE.Mesh(
        new THREE.PlaneGeometry(r.w * r.mpp, r.h * r.mpp).rotateX(-Math.PI / 2),
        mt,
      );
      m.position.set(r.x0 + (r.w * r.mpp) / 2, Y, r.z0 + (r.h * r.mpp) / 2);
      m.renderOrder = 0.3;
      m.receiveShadow = true;
      grp.add(m);
    }
    return grp;
  }

  // v3.0: the estate's own roads as real geometry, like the roads outside. Road reserves and pavement are the plan's own
  // polygons; the verges (grass nature strips, footpaths, concrete crossings) are vector outlines traced from the plan's road
  // raster (SITE.streets); line marking and the centre lines are thin ribbons. Before v3.0 all of this was paint on
  // the ground image (15-30 cm per pixel), which went soft and fuzzy up close.
  /* ---------- v3.1: lot boundaries, road frontage and the plan's crossovers (entries), drawn as geometry ----------
   Every line and arrow keeps a minimum size on screen, so it reads from the overview and stays sharp close up.
   Boundaries: thin white line on every lot edge. Frontage: thick white line on the edges that face a road.
   Entries: an arrow from the road into the lot at each crossover the plan draws (48: 36 in the estate linework, 12 on License Road in the grey road linework). */
  const ACC_PX = { value: 0.001 }; // metres per screen pixel at 1 m from the camera (set every frame)
  let bndMesh = null,
    accGroup = null;
  // the plan's crossovers for a lot: point on the boundary and v, the unit normal pointing out of the lot to the road
  function lotXos(l) {
    const P = l.poly,
      n = P.length,
      out = [];
    l.front.forEach((f) =>
      f.xo.forEach(([c, w]) => {
        const a = P[f.i],
          b = P[(f.i + 1) % n],
          L = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1,
          u = [(b[0] - a[0]) / L, (b[1] - a[1]) / L];
        const p = [a[0] + u[0] * c, a[1] + u[1] * c];
        let v = [-u[1], u[0]];
        if (inPoly(p[0] + v[0] * 0.5, p[1] + v[1] * 0.5, P)) v = [-v[0], -v[1]];
        out.push({ p, v, w, internal: f.internal });
      }),
    );
    return out;
  }
  function accMat(col, ord) {
    const m = new THREE.MeshBasicMaterial({
      color: col,
      side: THREE.DoubleSide,
      depthWrite: false,
      polygonOffset: true,
      polygonOffsetFactor: -4,
      polygonOffsetUnits: -4 - ord,
    });
    m.onBeforeCompile = (sh) => {
      sh.uniforms.uPx = ACC_PX;
      sh.vertexShader =
        "attribute vec2 aOff;\nattribute vec2 aSz;\nuniform float uPx;\n" +
        sh.vertexShader.replace(
          "#include <begin_vertex>",
          "vec4 accC = modelViewMatrix * vec4(position, 1.0);\nfloat accS = max(aSz.x, aSz.y * -accC.z * uPx);\nvec3 transformed = position + vec3(aOff.x, 0.0, aOff.y) * accS;",
        );
    };
    return m;
  }
  function accBuf() {
    const pos = [],
      off = [],
      sz = [],
      idx = [];
    return {
      idx,
      v(x, y, z, ox, oz, s0, s1) {
        pos.push(x, y, z);
        off.push(ox, oz);
        sz.push(s0, s1);
        return pos.length / 3 - 1;
      },
      mesh(mat, ord) {
        const g = new THREE.BufferGeometry();
        g.setAttribute("position", new THREE.Float32BufferAttribute(pos, 3));
        g.setAttribute("aOff", new THREE.Float32BufferAttribute(off, 2));
        g.setAttribute("aSz", new THREE.Float32BufferAttribute(sz, 2));
        g.setIndex(idx);
        const me = new THREE.Mesh(g, mat);
        me.renderOrder = ord;
        me.frustumCulled = false;
        return me;
      },
    };
  }
  // a line along pts, half width hw metres but never thinner than px screen pixels; centred on pts (side 0) or wholly on one side (+1 left, -1 right)
  function accLine(B, pts, closed, y, hw, px, side) {
    const k0 = side ? 0 : 1,
      k1 = side ? 2 * side : -1;
    const n = pts.length,
      nrm = (p, q) => {
        const dx = q[0] - p[0],
          dz = q[1] - p[1],
          L = Math.hypot(dx, dz) || 1;
        return [-dz / L, dx / L];
      };
    let first = -1,
      prev = -1;
    for (let i = 0; i < n; i++) {
      let m;
      const hasP = closed || i > 0,
        hasN = closed || i < n - 1,
        a = hasP ? nrm(pts[(i - 1 + n) % n], pts[i]) : null,
        b = hasN ? nrm(pts[i], pts[(i + 1) % n]) : null;
      if (a && b) {
        let mx = a[0] + b[0],
          mz = a[1] + b[1];
        const L = Math.hypot(mx, mz);
        if (L < 1e-6) {
          mx = b[0];
          mz = b[1];
        } else {
          mx /= L;
          mz /= L;
        }
        const c = Math.max(0.35, mx * b[0] + mz * b[1]);
        m = [mx / c, mz / c];
      } else m = a || b;
      const k = B.v(pts[i][0], y, pts[i][1], m[0] * k0, m[1] * k0, hw, px / 2);
      B.v(pts[i][0], y, pts[i][1], m[0] * k1, m[1] * k1, hw, px / 2);
      if (prev >= 0) B.idx.push(prev, prev + 1, k, prev + 1, k + 1, k);
      else first = k;
      prev = k;
    }
    if (closed && n > 2)
      B.idx.push(prev, prev + 1, first, prev + 1, first + 1, first);
  }
  function accessLayer() {
    // boundaries: every lot, every edge (a shared edge is drawn twice, in the same colour)
    const BB = accBuf();
    lots.forEach((l) => accLine(BB, l.poly, true, 0.2, 0.16, 1.5, 0));
    bndMesh = BB.mesh(accMat(0xffffff, 0), 4);
    scene.add(bndMesh);
    accGroup = new THREE.Group();
    // frontage: runs of consecutive road-facing edges, as a band just inside the lot (against the lot colour, not the pale footpath)
    const FB = accBuf();
    lots.forEach((l) => {
      const P = l.poly,
        n = P.length,
        on = new Set(l.front.map((f) => f.i));
      if (!on.size) return;
      let ar = 0;
      for (let i = 0; i < n; i++) {
        const a = P[i],
          b = P[(i + 1) % n];
        ar += a[0] * b[1] - b[0] * a[1];
      }
      const side = ar > 0 ? 1 : -1; // the side of the edges the lot is on (left normal = (-dz, dx))
      let s = [...on].find((i) => !on.has((i - 1 + n) % n));
      if (s === undefined) {
        accLine(FB, P, true, 0.21, 0.45, 5, side);
        return;
      }
      for (let k = 0, i = s; k < n; k++, i = (i + 1) % n) {
        if (!on.has(i) || on.has((i - 1 + n) % n)) continue;
        const run = [P[i]];
        let j = i;
        while (on.has(j) && run.length <= n) {
          run.push(P[(j + 1) % n]);
          j = (j + 1) % n;
        }
        accLine(FB, run, false, 0.21, 0.45, 5, side);
      }
    });
    accGroup.add(FB.mesh(accMat(0xffffff, 1), 5));
    // entries: an arrow on the crossover, pointing from the road into the lot (4.8 m long, at least 15 px on screen)
    const ARW = [
      [0, 2.4],
      [1.8, 0.4],
      [0.7, 0.4],
      [0.7, -2.4],
      [-0.7, -2.4],
      [-0.7, 0.4],
      [-1.8, 0.4],
    ];
    const grow = (Q, d) =>
      Q.map((p, i) => {
        const a = Q[(i - 1 + Q.length) % Q.length],
          b = Q[(i + 1) % Q.length],
          n1 = [p[1] - a[1], -(p[0] - a[0])],
          n2 = [b[1] - p[1], -(b[0] - p[0])],
          l1 = Math.hypot(...n1),
          l2 = Math.hypot(...n2);
        let mx = n1[0] / l1 + n2[0] / l2,
          mz = n1[1] / l1 + n2[1] / l2;
        const L = Math.hypot(mx, mz);
        mx /= L;
        mz /= L;
        const c = Math.max(0.4, (mx * n1[0]) / l1 + (mz * n1[1]) / l1);
        return [p[0] + (mx * d) / c, p[1] + (mz * d) / c];
      });
    const OUT = grow(ARW, -0.45); // the arrow is clockwise in (side, forward): a negative offset grows it
    const AB = accBuf(),
      OB = accBuf(),
      tri = (Q) =>
        THREE.ShapeUtils.triangulateShape(
          Q.map((q) => new THREE.Vector2(q[0], q[1])),
          [],
        );
    const put = (B, Q, x, y) => {
      const f = [-x.v[0], -x.v[1]],
        sd = [-f[1], f[0]],
        c = [x.p[0] + x.v[0] * 1.2, x.p[1] + x.v[1] * 1.2];
      const ks = Q.map((q) =>
        B.v(
          c[0],
          y,
          c[1],
          sd[0] * q[0] + f[0] * q[1],
          sd[1] * q[0] + f[1] * q[1],
          1,
          15 / 4.8,
        ),
      );
      tri(Q).forEach((t) => B.idx.push(ks[t[0]], ks[t[1]], ks[t[2]]));
    };
    lots.forEach((l) =>
      lotXos(l).forEach((x) => {
        put(OB, OUT, x, 0.22);
        put(AB, ARW, x, 0.23);
      }),
    );
    accGroup.add(
      OB.mesh(accMat(0x1d2427, 2), 6),
      AB.mesh(accMat(0xffffff, 3), 7),
    );
    return accGroup;
  }
  function sideName(v) {
    const b = ((Math.atan2(v[0], -v[1]) * 180) / Math.PI + 360) % 360;
    return [
      "north",
      "north-east",
      "east",
      "south-east",
      "south",
      "south-west",
      "west",
      "north-west",
    ][Math.round(b / 45) % 8];
  }
  // the same arrow as an SVG path for the site plan and the lot sheet (k = scale; 1 = 4.8 m long)
  function arrowD(x, k) {
    const f = [-x.v[0], -x.v[1]],
      sd = [-f[1], f[0]],
      c = [x.p[0] + x.v[0] * 1.2 * k, x.p[1] + x.v[1] * 1.2 * k];
    return (
      "M" +
      [
        [0, 2.4],
        [1.8, 0.4],
        [0.7, 0.4],
        [0.7, -2.4],
        [-0.7, -2.4],
        [-0.7, 0.4],
        [-1.8, 0.4],
      ]
        .map(
          (q) =>
            (c[0] + (sd[0] * q[0] + f[0] * q[1]) * k).toFixed(2) +
            " " +
            (c[1] + (sd[1] * q[0] + f[1] * q[1]) * k).toFixed(2),
        )
        .join("L") +
      "Z"
    );
  }
  function accessText(p) {
    const xs = lotXos(p);
    if (!xs.length)
      return "No crossover is drawn on the plan for this lot. Access point to be confirmed.";
    // v3.2: each crossover names its own road, by the same rule as the frontage line (estate road, License Road or Diggers Rest-Coimadai Road)
    const brg = (v) => (Math.atan2(v[0], -v[1]) + 2 * Math.PI) % (2 * Math.PI),
      est = xs.every((x) => x.internal >= 0.5);
    const road = (x) =>
      x.internal >= 0.5
        ? ""
        : x.p[1] > coimZ(x.p[0]) - 30
          ? "Diggers Rest-Coimadai Road"
          : "License Road";
    xs.sort((a, b) => brg(a.v) - brg(b.v)); // in compass order: north, east, south, west
    const sides = xs.map((x) => sideName(x.v)),
      part = (x) =>
        road(x)
          ? `${road(x)} (${sideName(x.v)} side)`
          : `the estate road on the ${sideName(x.v)} side`;
    if (xs.length === 1)
      return `Crossover from ${part(xs[0])}, as drawn on the plan`;
    return (
      (est
        ? `${xs.length} crossovers, from the estate roads on the ${sides.slice(0, -1).join(", ")} and ${sides[sides.length - 1]} sides`
        : `${xs.length} crossovers, from ${xs.slice(0, -1).map(part).join(", ")} and ${part(xs[xs.length - 1])}`) +
      ", as drawn on the plan"
    );
  }

  function estateRoads() {
    const grp = new THREE.Group(),
      Y = 0.05;
    const noise = (px, base, dark, light, n, rmax) => {
      const c = document.createElement("canvas");
      c.width = c.height = px;
      const x = c.getContext("2d"),
        R = rng(px + n);
      x.fillStyle = base;
      x.fillRect(0, 0, px, px);
      for (let i = 0; i < n; i++) {
        const cx = R() * px,
          cz = R() * px,
          r = 0.6 + R() * rmax;
        x.fillStyle = R() < 0.5 ? dark : light;
        x.beginPath();
        x.ellipse(cx, cz, r, r * (0.5 + R() * 0.6), R() * 3, 0, 7);
        x.fill();
      }
      const t = new THREE.CanvasTexture(c);
      t.wrapS = t.wrapT = THREE.RepeatWrapping;
      t.anisotropy = renderer.capabilities.getMaxAnisotropy();
      return t;
    };
    const asphT = noise(
      256,
      "#5f666b",
      "rgba(30,36,40,.16)",
      "rgba(220,222,224,.10)",
      2600,
      1.1,
    );
    asphT.repeat.set(0.25, 0.25); // 4 m tile
    const grassT = noise(
      256,
      "#93b071",
      "rgba(60,100,40,.14)",
      "rgba(250,255,235,.12)",
      1400,
      2.2,
    );
    grassT.repeat.set(0.125, 0.125); // 8 m tile
    const mat = (col, map) =>
      lam(
        map ? 0xffffff : col,
        map ? { map, depthWrite: false } : { depthWrite: false },
      );
    const add = (geo, m, ord) => {
      const me = new THREE.Mesh(geo, m);
      me.position.y = Y;
      me.renderOrder = ord;
      me.receiveShadow = true;
      grp.add(me);
    };
    const V = (p) => new THREE.Vector2(p[0], -p[1]);
    const shape = (outer, holes) => {
      const s = new THREE.Shape(outer.map(V));
      (holes || []).forEach((h) => s.holes.push(new THREE.Path(h.map(V))));
      return s;
    };
    const flatGeo = (shapes) =>
      new THREE.ShapeGeometry(shapes, 1).rotateX(-Math.PI / 2);
    const dec = (r) => {
      const out = [];
      let x = 0,
        z = 0;
      for (let k = 0; k < r.length; k += 2) {
        x += r[k];
        z += r[k + 1];
        out.push([x / 100, z / 100]);
      }
      return out;
    };
    const S = D.streets || {},
      groups = (k) =>
        (S[k] || []).map((g) => {
          const rs = g.map(dec);
          return shape(rs[0], rs.slice(1));
        });
    add(flatGeo(D.roadReserves.map((p) => shape(p))), mat("#d5d3cc"), 1.1); // kerb and verge base (light concrete)
    add(flatGeo(groups("grass")), mat(0, grassT), 1.2); // nature strips
    add(flatGeo(groups("path")), mat("#c4c1b8"), 1.25); // footpaths
    add(flatGeo(groups("conc")), mat("#d9d6cc"), 1.25); // concrete crossings and paths
    add(flatGeo(D.pave.map((p) => shape(p))), mat(0, asphT), 1.3); // carriageway
    // ribbons: gutters, the plan's line marking, and the illustrative broken centre line (3 m line, 9 m gap)
    const nrm = (p, q) => {
      const dx = q[0] - p[0],
        dz = q[1] - p[1],
        L = Math.hypot(dx, dz) || 1;
      return [-dz / L, dx / L];
    };
    const strip = (pts, w, P, I) => {
      const h = w / 2,
        n = pts.length,
        b0 = P.length / 3;
      if (n < 2) return;
      for (let i = 0; i < n; i++) {
        let m;
        if (i === 0) m = nrm(pts[0], pts[1]);
        else if (i === n - 1) m = nrm(pts[n - 2], pts[n - 1]);
        else {
          const a = nrm(pts[i - 1], pts[i]),
            b = nrm(pts[i], pts[i + 1]);
          let mx = a[0] + b[0],
            mz = a[1] + b[1];
          const L = Math.hypot(mx, mz) || 1;
          mx /= L;
          mz /= L;
          const c = Math.max(0.4, mx * a[0] + mz * a[1]);
          m = [mx / c, mz / c];
        }
        P.push(
          pts[i][0] + m[0] * h,
          0,
          pts[i][1] + m[1] * h,
          pts[i][0] - m[0] * h,
          0,
          pts[i][1] - m[1] * h,
        );
        if (i) {
          const k = b0 + (i - 1) * 2;
          I.push(k, k + 2, k + 1, k + 1, k + 2, k + 3);
        }
      }
    };
    const geom = (P, I) => {
      const g = new THREE.BufferGeometry();
      g.setAttribute("position", new THREE.Float32BufferAttribute(P, 3));
      g.setAttribute(
        "normal",
        new THREE.Float32BufferAttribute(
          P.map((_, k) => (k % 3 === 1 ? 1 : 0)),
          3,
        ),
      );
      g.setIndex(I);
      return g;
    };
    const lines = (ls, w, col, ord) => {
      const P = [],
        I = [];
      ls.forEach((l) => strip(l, w, P, I));
      if (I.length) add(geom(P, I), mat(col), ord);
    };
    const dashed = (ls, w, onL, off, col, ord) => {
      const P = [],
        I = [];
      ls.forEach((pts) => {
        let s = 0,
          next = 0;
        for (let i = 1; i < pts.length; i++) {
          const a = pts[i - 1],
            b = pts[i],
            L = Math.hypot(b[0] - a[0], b[1] - a[1]);
          while (next + onL <= s + L) {
            const t0 = (next - s) / L,
              t1 = (next + onL - s) / L;
            strip(
              [
                [a[0] + (b[0] - a[0]) * t0, a[1] + (b[1] - a[1]) * t0],
                [a[0] + (b[0] - a[0]) * t1, a[1] + (b[1] - a[1]) * t1],
              ],
              w,
              P,
              I,
            );
            next += onL + off;
          }
          if (next < s + L && next + onL > s + L) next = s + L;
          s += L;
        }
      });
      if (I.length) add(geom(P, I), mat(col), ord);
    };
    // (the plan's gutter lines are left out: traced with steps, they drew a wobbly grey line inside the kerb)
    lines(D.marks, 0.15, "#f2f1ea", 1.4);
    dashed(D.centrelines || [], 0.18, 3, 9, "#f4f3ee", 1.4);
    licenseRoad(grp, grassT); // v3.3: License Road frontage
    return grp;
  }

  function makeEstate(estImg) {
    const N = big ? 4096 : 2048,
      c = document.createElement("canvas");
    c.width = N;
    c.height = Math.round((N * EH) / EW);
    const S = N / EW,
      x = c.getContext("2d"),
      R = rng(23),
      { path, stroke, fill } = drawer(x, EX0, EZ0, S);
    const speckle = (clip, n, dark, light, rmax) => {
      x.save();
      clip();
      x.clip();
      for (let i = 0; i < n; i++) {
        const cx = EX0 + R() * EW,
          cz = EZ0 + R() * EH,
          r = 0.25 + R() * rmax;
        x.fillStyle = R() < 0.5 ? dark : light;
        x.beginPath();
        x.ellipse(cx, cz, r, r * (0.5 + R() * 0.6), R() * 3, 0, 7);
        x.fill();
      }
      x.restore();
    };
    // (v3.0: road reserves, pavement, verges, gutters and line marking are geometry now: estateRoads())
    // reserves: open grass (no works are shown on the plan)
    const res = [D.reserves.main.poly, D.reserves.small.poly];
    res.forEach((p) => {
      path(p, true);
      fill("#a8c38c");
    });
    speckle(
      () => {
        x.beginPath();
        res.forEach((p) => {
          p.forEach((q, i) =>
            i ? x.lineTo(q[0], q[1]) : x.moveTo(q[0], q[1]),
          );
          x.closePath();
        });
      },
      big ? 9000 : 4000,
      "rgba(60,100,40,.10)",
      "rgba(250,255,235,.10)",
      0.9,
    );

    // each lot: landscaped base, then the illustrative site works
    lots.forEach((l) => {
      const pl = l.plan,
        { rect, r, b } = { rect: pl.rect, r: pl.r, b: pl.b };
      x.save();
      path(l.poly, true);
      x.clip();
      fill("#b4c79a");
      const poly = (q) => {
        path(q, true);
      };
      // car park and aisle (asphalt) across the front, behind a 3 m landscaping strip
      if (pl.layout === "side") {
        poly(rect(r.s0 - 40, r.s1 + 40, r.t0 + 3, b.t0));
        fill("#6a7176");
        poly(
          rect(
            pl.left ? r.s0 - 40 : pl.hs[0],
            pl.left ? pl.hs[1] : r.s1 + 40,
            r.t0 + 3,
            r.t1 + 40,
          ),
        );
        fill("#c9c7bf"); // concrete hardstand down the side
        poly(
          rect(
            pl.left ? r.s0 - 40 : pl.hs[0],
            pl.left ? pl.hs[1] : r.s1 + 40,
            b.t0,
            r.t1 + 40,
          ),
        );
        x.fillStyle = "rgba(0,0,0,.04)";
        x.fill();
      } else {
        poly(rect(pl.off.s0 - 6, pl.off.s1 + 6, r.t0 + 3, b.t0));
        fill("#6a7176");
        const a0 = pl.left ? pl.off.s1 + 6 : r.s0,
          a1 = pl.left ? r.s1 : pl.off.s0 - 6;
        poly(rect(a0, a1, r.t0 + 3, b.t0));
        fill("#c9c7bf"); // concrete truck apron
      }
      // driveway from the crossover
      {
        const X = pl.X,
          u = pl.u,
          v = pl.v,
          h = pl.dw / 2;
        poly([
          [X[0] - u[0] * h - v[0] * 3, X[1] - u[1] * h - v[1] * 3],
          [X[0] + u[0] * h - v[0] * 3, X[1] + u[1] * h - v[1] * 3],
          pl.P(pl.sc + h, r.t0 + 3.2),
          pl.P(pl.sc - h, r.t0 + 3.2),
        ]);
      }
      fill(
        pl.layout === "side" &&
          pl.sc >= pl.hs[0] - 0.1 &&
          pl.sc <= pl.hs[1] + 0.1
          ? "#c9c7bf"
          : "#6a7176",
      );
      // concrete footpath to the office entry and around the office front
      poly(rect(pl.off.s0, pl.off.s1, b.t0 - 1.6, b.t0));
      fill("#d9d6cc");
      // mulched garden bed along the frontage strip (3D shrubs stand in it), clear of the driveway
      [
        [r.s0 - 40, pl.sc - pl.dw / 2 - 0.8],
        [pl.sc + pl.dw / 2 + 0.8, r.s1 + 40],
      ].forEach(([a, z]) => {
        if (z > a) {
          poly(rect(a, z, r.t0 + 0.7, r.t0 + 2.3));
          fill("#857560");
        }
      });
      // soft contact shadow where the walls meet the ground
      x.save();
      x.shadowColor = "rgba(25,28,30,.6)";
      x.shadowBlur = 1.6 * S;
      poly(rect(b.s0, b.s1, b.t0, b.t1));
      fill("rgba(25,28,30,.55)");
      x.restore();
      // low groundcover in the beds
      for (let s = r.s0 + 1.5; s < r.s1 - 1; s += 1.6) {
        if (Math.abs(s - pl.sc) < pl.dw / 2 + 0.8) continue;
        const p = pl.P(s, r.t0 + 1.5 + (R() - 0.5) * 0.8);
        x.beginPath();
        x.arc(p[0], p[1], 0.45 + R() * 0.35, 0, 7);
        fill(R() < 0.5 ? "#6f8f55" : "#7f9c5f");
      }
      // stall lines and the accessible stall
      const seg = (a, b2, w, col) => {
        path([a, b2]);
        stroke(w, col);
      };
      pl.stalls.forEach((m) => {
        if (m === pl.accStall) {
          poly(rect(m - 1.3, m + 1.3, pl.st0, pl.st0 + 5.4));
          fill("#2c6fb3");
          poly(rect(m + 1.3, m + 3.7, pl.st0, pl.st0 + 5.4));
          x.fillStyle = "rgba(255,255,255,.0)";
          x.fill();
          const cpt = pl.P(m, pl.st0 + 2.7);
          x.beginPath();
          x.arc(cpt[0], cpt[1], 0.55, 0, 7);
          stroke(0.12, "#ffffff");
        }
        [m - 1.3, m + 1.3].forEach((s) =>
          seg(pl.P(s, pl.st0), pl.P(s, pl.st0 + 5.4), 0.1, "#f2f1ea"),
        );
      });
      if (pl.stalls.length) {
        const s0 = Math.min(...pl.stalls) - 1.3,
          s1 = Math.max(...pl.stalls) + 1.3;
        seg(pl.P(s0, pl.st0 + 0.15), pl.P(s1, pl.st0 + 0.15), 0.14, "#d9d6cc");
      }
      // hardstand: door aprons and a painted walkway from the office
      if (pl.layout === "side") {
        pl.doors.forEach((d) => {
          const s = pl.left ? pl.hs[1] : pl.hs[0],
            sgn = pl.left ? -1 : 1;
          poly([
            pl.P(s, d.at - d.w / 2 - 0.4),
            pl.P(s + sgn * 6, d.at - d.w / 2 - 0.4),
            pl.P(s + sgn * 6, d.at + d.w / 2 + 0.4),
            pl.P(s, d.at + d.w / 2 + 0.4),
          ]);
          x.fillStyle = "rgba(0,0,0,.06)";
          x.fill();
        });
      }
      // site boundary
      x.restore();
      path(l.poly, true);
      stroke(0.45, "rgba(47,59,64,.35)");
      path(l.poly, true);
      stroke(0.22, "#f7f6f0");
    });
    const t = new THREE.CanvasTexture(c);
    t.anisotropy = renderer.capabilities.getMaxAnisotropy();
    t.minFilter = THREE.LinearMipmapLinearFilter;
    return t;
  }

  /* ---------- build ---------- */
  let o3, tc;
  async function build() {
    renderer.setPixelRatio(Math.min(devicePixelRatio || 1, 1.5)); // v3.0: 1.5, not 2: about 9 ms a frame instead of 22 at 1280 x 800 on a retina screen, so orbit and zoom stay smooth
    renderer.shadowMap.enabled = true;
    renderer.shadowMap.type = THREE.PCFSoftShadowMap;
    scene = new THREE.Scene();
    scene.fog = new THREE.Fog(0xe9e7df, 1500, 4200);
    camera = new THREE.PerspectiveCamera(38, 1, 1, 9000);
    controls = new THREE.OrbitControls(camera, canvas);
    controls.enableDamping = !reduced;
    controls.dampingFactor = 0.09;
    controls.maxPolarAngle = Math.PI * 0.485;
    controls.minDistance = 25;
    controls.maxDistance = 2400;
    controls.screenSpacePanning = false;
    o3 = new THREE.Object3D();
    tc = new THREE.Color();

    // a soft daytime sky baked into an environment map: what the glass, metal roofs and cars reflect
    {
      const sky = new THREE.Scene(),
        m = new THREE.ShaderMaterial({
          side: THREE.BackSide,
          depthWrite: false,
          vertexShader:
            "varying vec3 v; void main(){ v = normalize(position); gl_Position = projectionMatrix*modelViewMatrix*vec4(position,1.); }",
          fragmentShader:
            "varying vec3 v; void main(){ float h = v.y; vec3 top = vec3(.36,.55,.76), hor = vec3(.88,.91,.92), gnd = vec3(.50,.48,.42);" +
            " vec3 c = h > 0. ? mix(hor, top, pow(h, .5)) : mix(hor, gnd, pow(-h, .35)); float s = max(dot(v, normalize(vec3(-.31,.74,-.62))), 0.);" +
            " c += vec3(1.,.94,.82)*(pow(s, 400.)*6. + pow(s, 12.)*.25); gl_FragColor = vec4(c, 1.); }",
        });
      sky.add(new THREE.Mesh(new THREE.SphereGeometry(100, 48, 24), m));
      const pm = new THREE.PMREMGenerator(renderer);
      scene.environment = pm.fromScene(sky, 0.01).texture;
      pm.dispose();
    }
    scene.add(new THREE.HemisphereLight(0xffffff, 0xb9b3a4, 0.66));
    // sun from the north-north-west (southern hemisphere): shadows fall to the south-south-east
    const sun = new THREE.DirectionalLight(0xfff1dc, 0.62);
    sun.position.set(-260, 620, -520);
    sun.target.position.set(0, 0, 0);
    sun.castShadow = true;
    const sc = sun.shadow.camera;
    sc.left = -430;
    sc.right = 430;
    sc.top = 430;
    sc.bottom = -430;
    sc.near = 100;
    sc.far = 1800;
    const sm = big ? 4096 : 2048;
    sun.shadow.mapSize.set(sm, sm);
    sun.shadow.bias = -0.0006;
    sun.shadow.normalBias = 0.6;
    scene.add(sun, sun.target);
    sunL = sun;

    bldGroup = new THREE.Group();
    labGroup = new THREE.Group();
    dimGroup = new THREE.Group();
    ringGroup = new THREE.Group();
    padGroup = new THREE.Group();
    const [estImg, ctxImg] = await Promise.all([
      loadImg(D.rasters.estate.file),
      loadImg(D.rasters.context.file),
    ]);

    // ground: open paddock beyond, the context canvas, then the estate canvas on top
    const far = new THREE.Mesh(
      new THREE.PlaneGeometry(20000, 20000).rotateX(-Math.PI / 2),
      lam(GROUND),
    );
    far.position.y = -0.05;
    far.receiveShadow = true;
    scene.add(far);
    const cg = new THREE.Mesh(
      new THREE.PlaneGeometry(CW, CH).rotateX(-Math.PI / 2),
      lam(0xffffff, { map: makeContext(ctxImg) }),
    );
    cg.position.set(CX0 + CW / 2, 0, CZ0 + CH / 2);
    cg.receiveShadow = true;
    scene.add(cg);
    scene.add(contextRoads(ctxImg));
    const eg = new THREE.Mesh(
      new THREE.PlaneGeometry(EW, EH).rotateX(-Math.PI / 2),
      lam(0xffffff, {
        map: makeEstate(estImg),
        transparent: true,
        depthWrite: false,
      }),
    );
    eg.position.set(EX0 + EW / 2, 0.04, EZ0 + EH / 2);
    eg.receiveShadow = true;
    eg.renderOrder = 1;
    scene.add(eg);
    scene.add(estateRoads());
    scene.add(accessLayer()); // v3.1: boundaries, frontage and entries

    // lot pads (shown with the built look off: lots coloured by status) and status bands (with the built look on)
    const padMats = {};
    Object.keys(STATUS).forEach(
      (k) =>
        (padMats[k] = lam(COL[k], {
          polygonOffset: true,
          polygonOffsetFactor: -2,
        })),
    );
    const padDim = lam(0xd5d4cc, {
        polygonOffset: true,
        polygonOffsetFactor: -2,
      }),
      padPlain = lam(0xe6e4dc, {
        polygonOffset: true,
        polygonOffsetFactor: -2,
      });
    const ringMats = {};
    Object.keys(STATUS).forEach(
      (k) =>
        (ringMats[k] = new THREE.MeshBasicMaterial({
          color: COL[k],
          polygonOffset: true,
          polygonOffsetFactor: -3,
        })),
    );
    const stgPad = {},
      stgRing = {};
    Object.keys(STG).forEach((k) => {
      stgPad[k] = lam(STG[k], {
        polygonOffset: true,
        polygonOffsetFactor: -2,
      });
      stgRing[k] = new THREE.MeshBasicMaterial({
        color: STG[k],
        polygonOffset: true,
        polygonOffsetFactor: -3,
      });
    });
    Object.assign(MATS, {
      padMats,
      padDim,
      padPlain,
      ringMats,
      stgPad,
      stgRing,
    });
    lots.forEach((l) => {
      const pad = flat(l.poly, 0.12, padPlain);
      pad.userData.lot = l;
      pad.renderOrder = 2;
      padGroup.add(pad);
      meshes.push(pad);
      l.pad = pad;
      // status band: 1.1 m inside the boundary
      const qs = [],
        P = l.poly,
        n = P.length;
      for (let i = 0; i < n; i++) {
        const a = P[i],
          b = P[(i + 1) % n],
          dx = b[0] - a[0],
          dz = b[1] - a[1],
          len = Math.hypot(dx, dz);
        if (len < 0.3) continue;
        let nx = -dz / len,
          nz = dx / len;
        const mx = (a[0] + b[0]) / 2,
          mz = (a[1] + b[1]) / 2;
        if (!inPoly(mx + nx * 0.6, mz + nz * 0.6, P)) {
          nx = -nx;
          nz = -nz;
        }
        qs.push([
          a,
          b,
          [b[0] + nx * 1.1, b[1] + nz * 1.1],
          [a[0] + nx * 1.1, a[1] + nz * 1.1],
        ]);
      }
      const pos = [];
      qs.forEach((q) => {
        const up =
          (q[1][0] - q[0][0]) * (q[2][1] - q[0][1]) -
            (q[1][1] - q[0][1]) * (q[2][0] - q[0][0]) <
          0;
        const r = up ? q : [q[3], q[2], q[1], q[0]];
        [0, 1, 2, 0, 2, 3].forEach((k) => pos.push(r[k][0], 0, r[k][1]));
      });
      const g = new THREE.BufferGeometry();
      g.setAttribute("position", new THREE.Float32BufferAttribute(pos, 3));
      const ring = new THREE.Mesh(g, ringMats[l.status]);
      ring.position.y = 0.16;
      ring.renderOrder = 3;
      ringGroup.add(ring);
      l.ring = ring;
    });
    scene.add(padGroup, ringGroup);

    buildLots();
    buildDressing();
    buildSpots();
    scene.add(bldGroup, labGroup, dimGroup);
    paint();
    setView(location.hash === "#spin" ? "overview" : "overview", true);
    resize();
    canvas.addEventListener("pointermove", onMove);
    canvas.addEventListener("pointerleave", () => setHover(null));
    canvas.addEventListener("pointerdown", (e) => {
      down = [e.clientX, e.clientY];
      canvas.classList.add("grabbing");
      $("#hint").style.display = "none";
      anim = null;
    });
    canvas.addEventListener("pointerup", (e) => {
      canvas.classList.remove("grabbing");
      if (down && Math.hypot(e.clientX - down[0], e.clientY - down[1]) < 6) {
        const sp = pickSpot(e);
        if (sp !== null) moveToSpot(sp);
        else {
          const p = pick(e);
          if (p && match(p)) select(p);
          else if (!walk) select(null);
        }
      }
      down = null;
    });
    stage.addEventListener("wheel", wheelZoom, {
      capture: true,
      passive: false,
    });
    canvas.addEventListener(
      "wheel",
      (e) => {
        if (!walk) return;
        e.preventDefault();
        st.wfov = clamp(st.wfov + e.deltaY * 0.04, 26, 75);
        resize();
      },
      { passive: false },
    );
    new ResizeObserver(resize).observe(stage);
    (document.fonts && document.fonts.load
      ? Promise.race([
          Promise.all([
            document.fonts.load(`600 64px "Hanken Grotesk"`),
            document.fonts.load(`500 64px "Hanken Grotesk"`),
            document.fonts.load(`700 64px "Hanken Grotesk"`),
          ]),
          new Promise((r) => setTimeout(r, 1500)),
        ])
      : Promise.resolve()
    ).then(buildLabels, buildLabels);
    requestAnimationFrame(tick);
  }
  const MATS = {};

  /* ---------- buildings (illustrative) ---------- */
  // Each lot: a tilt-panel and metal-clad warehouse with a two-storey glazed office at the front corner, roller doors
  // with frames, head boxes and bollards, a personal-access door, an entry door under an awning, parapet capping,
  // skylights, roof plant, solar on some roofs, black palisade fencing to the side and rear boundaries with a sliding
  // gate, a blank tenant sign. Sizes follow common practice for small industrial lots; none of it is from the plan.
  const INST = {
    cars: [],
    trucks: [],
    bollards: [],
    trees: [],
    lights: [],
    hvac: [],
    shrubs: [],
  };
  function buildLots() {
    // textures (illustrative finishes)
    const clad = canvasTex(256, 256, (x, w, h) => {
      // 8 m wide x 12 m tall: ribbed sheet over a 1.2 m precast plinth
      x.fillStyle = "#f4f4f1";
      x.fillRect(0, 0, w, h);
      for (let i = 0; i < w; i += 8) {
        x.fillStyle = "rgba(0,0,0,.12)";
        x.fillRect(i, 0, 2, h * 0.9);
        x.fillStyle = "rgba(255,255,255,.55)";
        x.fillRect(i + 2, 0, 1, h * 0.9);
      }
      const ao = x.createLinearGradient(0, h * 0.62, 0, h * 0.9);
      ao.addColorStop(0, "rgba(0,0,0,0)");
      ao.addColorStop(1, "rgba(30,32,34,.08)");
      x.fillStyle = ao;
      x.fillRect(0, h * 0.62, w, h * 0.28); // soft shade towards the ground
      x.fillStyle = "#e4e3de";
      x.fillRect(0, h * 0.9, w, h * 0.1);
      x.fillStyle = "rgba(0,0,0,.2)";
      x.fillRect(0, h * 0.9, w, 1.5);
      x.fillRect(w - 1.5, h * 0.9, 1.5, h * 0.1);
    });
    const precast = canvasTex(256, 256, (x, w, h) => {
      // 6 m wide panels: a shadow-line joint, two fine reveals, a soft base shade
      x.fillStyle = "#f3f2ee";
      x.fillRect(0, 0, w, h);
      const g = x.createLinearGradient(0, 0, w, 0);
      g.addColorStop(0, "rgba(0,0,0,.035)");
      g.addColorStop(0.5, "rgba(255,255,255,.05)");
      g.addColorStop(1, "rgba(0,0,0,.02)");
      x.fillStyle = g;
      x.fillRect(0, 0, w, h);
      x.fillStyle = "rgba(0,0,0,.24)";
      x.fillRect(w - 2.5, 0, 2.5, h);
      x.fillStyle = "rgba(255,255,255,.6)";
      x.fillRect(0, 0, 1, h);
      x.fillStyle = "rgba(0,0,0,.09)";
      x.fillRect(0, h * 0.24, w, 2);
      x.fillRect(0, h * 0.58, w, 2);
      const ao = x.createLinearGradient(0, h * 0.7, 0, h);
      ao.addColorStop(0, "rgba(0,0,0,0)");
      ao.addColorStop(1, "rgba(30,32,34,.09)");
      x.fillStyle = ao;
      x.fillRect(0, h * 0.7, w, h * 0.3);
    });
    const glass = canvasTex(256, 256, (x, w, h) => {
      // 6 m x 7.4 m: two storeys of clear glazing reflecting the sky, slab edge, mullions
      x.fillStyle = "#2b3a44";
      x.fillRect(0, 0, w, h);
      const band = (y0, y1) => {
        const g = x.createLinearGradient(0, y0, 0, y1);
        g.addColorStop(0, "#b9d2dd");
        g.addColorStop(0.45, "#7d9fb0");
        g.addColorStop(1, "#3f5a69");
        x.fillStyle = g;
        x.fillRect(0, y0, w, y1 - y0);
        x.fillStyle = "rgba(255,255,255,.22)";
        x.beginPath();
        x.moveTo(w * 0.05, y0);
        x.lineTo(w * 0.38, y0);
        x.lineTo(w * 0.18, y1);
        x.lineTo(0, y1);
        x.closePath();
        x.fill();
        x.fillStyle = "rgba(255,255,255,.10)";
        x.beginPath();
        x.moveTo(w * 0.55, y0);
        x.lineTo(w * 0.68, y0);
        x.lineTo(w * 0.56, y1);
        x.lineTo(w * 0.45, y1);
        x.closePath();
        x.fill();
        x.fillStyle = "rgba(30,40,45,.35)";
        x.fillRect(0, y1 - (y1 - y0) * 0.38, w, (y1 - y0) * 0.38);
      }; // interior shade low in each pane
      band(h * 0.06, h * 0.47);
      band(h * 0.55, h * 0.94);
      x.fillStyle = "#2a2d2f";
      for (let i = 0; i < w; i += 64) x.fillRect(i, 0, 3, h);
      x.fillRect(0, h * 0.47, w, h * 0.08);
      x.fillStyle = "#2a2d2f";
      x.fillRect(0, 0, w, h * 0.06);
      x.fillRect(0, h * 0.94, w, h * 0.06);
    });
    const roller = canvasTex(64, 128, (x, w, h) => {
      x.fillStyle = "#c3c7c6";
      x.fillRect(0, 0, w, h);
      for (let y = 0; y < h; y += 4) {
        x.fillStyle = "rgba(0,0,0,.18)";
        x.fillRect(0, y, w, 1);
        x.fillStyle = "rgba(255,255,255,.35)";
        x.fillRect(0, y + 1, w, 1);
      }
      x.fillStyle = "#7f8586";
      x.fillRect(0, h - 6, w, 6);
    });
    const roofT = canvasTex(256, 256, (x, w, h) => {
      x.fillStyle = "#d0d4d4";
      x.fillRect(0, 0, w, h);
      for (let i = 0; i < w; i += 8) {
        x.fillStyle = "rgba(0,0,0,.06)";
        x.fillRect(i, 0, 1.5, h);
        x.fillStyle = "rgba(255,255,255,.35)";
        x.fillRect(i + 2, 0, 1, h);
      }
    });
    const solarT = canvasTex(128, 128, (x, w, h) => {
      x.fillStyle = "#1d2b3e";
      x.fillRect(0, 0, w, h);
      x.strokeStyle = "#8796a6";
      x.lineWidth = 1;
      for (let i = 0; i <= w; i += 16) {
        x.beginPath();
        x.moveTo(i, 0);
        x.lineTo(i, h);
        x.stroke();
      }
      for (let j = 0; j <= h; j += 32) {
        x.beginPath();
        x.moveTo(0, j);
        x.lineTo(w, j);
        x.stroke();
      }
      x.fillStyle = "#c4ccd3";
      x.fillRect(0, 0, w, 2);
      x.fillRect(0, 0, 2, h);
    });
    const fenceT = canvasTex(64, 64, (x, w, h) => {
      x.clearRect(0, 0, w, h);
      x.fillStyle = "#1c1f21";
      for (let i = 0; i < w; i += 8) x.fillRect(i, 3, 2.5, h - 3);
      x.fillRect(0, 8, w, 3);
      x.fillRect(0, h - 12, w, 3);
      for (let i = 0; i < w; i += 8) {
        x.beginPath();
        x.moveTo(i - 1, 4);
        x.lineTo(i + 1.25, 0);
        x.lineTo(i + 3.5, 4);
        x.fill();
      }
    });
    const M = {
      // walls: the warm sun and the beige ground bounce light a vertical wall to only about 80%, so white read as beige.
      // Lift the wall colour (above 1) and cool it slightly: sunlit walls render white, shaded walls a light neutral grey.
      // A soft fill (emissive, through the same texture so ribs and joints stay) keeps walls in shade a light grey-white.
      clad: lam(new THREE.Color(1.1, 1.12, 1.17), {
        map: clad,
        vertexColors: true,
        emissive: 0x2e3032,
        emissiveMap: clad,
      }),
      precast: lam(new THREE.Color(1.1, 1.12, 1.17), {
        map: precast,
        vertexColors: true,
        emissive: 0x2e3032,
        emissiveMap: precast,
      }),
      glass: std(0xffffff, {
        map: glass,
        roughness: 0.05,
        metalness: 0.25,
        envMapIntensity: 1.25,
      }),
      roller: std(0xffffff, {
        map: roller,
        vertexColors: true,
        roughness: 0.42,
        metalness: 0.45,
        envMapIntensity: 0.8,
      }),
      roof: std(0xffffff, {
        map: roofT,
        roughness: 0.38,
        metalness: 0.55,
        envMapIntensity: 0.75,
      }),
      dark: lam(0x2a3034, { vertexColors: true }),
      acc: lam(0xffffff, { vertexColors: true }),
      solid: lam(0xffffff, { vertexColors: true }),
      solar: std(0xffffff, {
        map: solarT,
        roughness: 0.15,
        metalness: 0.6,
        envMapIntensity: 1.2,
      }),
      sky: lam(0xeef4f6, { emissive: 0x30383b }),
      fence: lam(0xffffff, {
        map: fenceT,
        alphaTest: 0.5,
        side: THREE.DoubleSide,
        transparent: false,
      }),
    };
    Object.assign(MATS, M);
    const fenceDone = new Set();
    lots.forEach((l) => {
      const pl = l.plan,
        F = { P: pl.P, u: pl.u, v: pl.v },
        b = pl.b,
        o = pl.off,
        H = pl.H,
        R = rng(l.id * 31 + 7);
      const G = {
        clad: new GB(),
        precast: new GB(),
        glass: new GB(),
        roller: new GB(),
        roof: new GB(),
        dark: new GB(),
        acc: new GB(),
        solid: new GB(),
        solar: new GB(),
        sky: new GB(),
        fence: new GB(),
      };
      const wall = tcol(pl.wall),
        acc = tcol(pl.acc),
        dark = tcol("#2a3034"),
        trim = tcol("#3a4246"),
        white = tcol("#f1f1ee"),
        conc = tcol("#f3f2ee"),
        door = tcol(R() < 0.5 ? "#c3c7c6" : pl.wall);
      // warehouse: the street front is precast (with the office in front of it), the other walls are metal clad
      const sideFace = pl.layout === "side" ? (pl.left ? "s" : "S") : "";
      G.clad.box(F, b.s0, b.s1, b.t0, b.t1, 0, H, wall, {
        faces: "FsS",
        tile: [8, 12],
      });
      G.precast.box(F, b.s0, b.s1, b.t0, b.t1, 0, H + 0.9, conc, {
        faces: "f",
        tile: [6, H + 0.9],
      });
      G.roof.box(
        F,
        b.s0 + 0.3,
        b.s1 - 0.3,
        b.t0 + 0.3,
        b.t1 - 0.3,
        0,
        H + 0.15,
        null,
        { faces: "t", tile: [8, 8] },
      );
      // parapet: a band above the roof line all round, higher at the street front, with a dark capping
      G.clad.box(F, b.s0, b.s1, b.t0, b.t1, H, H + 0.9, wall, {
        faces: "FsS",
        tile: [8, 12],
      });
      G.dark.box(
        F,
        b.s0 - 0.08,
        b.s1 + 0.08,
        b.t0 - 0.08,
        b.t0 + 0.25,
        H + 0.9,
        H + 1.05,
        trim,
        { faces: "tfsS" },
      );
      G.dark.box(
        F,
        b.s0 - 0.08,
        b.s0 + 0.25,
        b.t0,
        b.t1 + 0.08,
        H + 0.9,
        H + 1.05,
        trim,
        { faces: "tsFf" },
      );
      G.dark.box(
        F,
        b.s1 - 0.25,
        b.s1 + 0.08,
        b.t0,
        b.t1 + 0.08,
        H + 0.9,
        H + 1.05,
        trim,
        { faces: "tSFf" },
      );
      G.dark.box(
        F,
        b.s0,
        b.s1,
        b.t1 - 0.25,
        b.t1 + 0.08,
        H + 0.9,
        H + 1.05,
        trim,
        { faces: "tF" },
      );
      // accent band across the street front (stopping at the office's feature column)
      if (o.s0 - b.s0 > 0.2)
        G.acc.panel(F, "t0", b.s0, o.s0, H - 0.55, H + 0.25, b.t0, 0.03, acc);
      if (b.s1 - o.s1 > 0.2)
        G.acc.panel(F, "t0", o.s1, b.s1, H - 0.55, H + 0.25, b.t0, 0.03, acc);
      // skylights: translucent strips across the roof every 6 m
      for (let t = b.t0 + 4; t < b.t1 - 3; t += 6)
        G.sky.box(F, b.s0 + 2, b.s1 - 2, t, t + 1, H + 0.16, H + 0.22, null, {
          faces: "t",
        });
      // two-storey office: glazed to the street and to the car park side
      G.glass.panel(F, "t0", o.s0, o.s1, 0, o.h, b.t0, 0.05, null, [6, o.h]);
      const offSideFace =
        pl.layout === "side" ? (pl.left ? "s1" : "s0") : pl.left ? "s0" : "s1";
      const offSidePlane = offSideFace === "s1" ? b.s1 : b.s0;
      G.glass.panel(
        F,
        offSideFace,
        o.t0,
        o.t1,
        0,
        o.h,
        offSidePlane,
        0.05,
        null,
        [6, o.h],
      );
      // office feature: a charcoal portal frame around the street glazing, standing 1 m proud of the wall, a charcoal
      // column above it to the parapet, and vertical fins (timber-look on some lots). Own random stream, so the cars,
      // trees and shrubs of every lot stay where they were.
      const R2 = rng(l.id * 53 + 11),
        FR = ["#2E3032", "#383A3B", "#44474A", "#2F3A40"],
        frame = tcol(FR[Math.floor(R2() * FR.length)]);
      const finC = R2() < 0.55 ? tcol("#A5704A") : frame,
        fd = 1.0,
        fw = 0.45,
        hd = Math.min(o.h + 1.0, H + 0.6);
      G.solid.box(F, o.s0, o.s0 + fw, b.t0 - fd, b.t0, 0, hd, frame, {
        faces: "tfsS",
      });
      G.solid.box(F, o.s1 - fw, o.s1, b.t0 - fd, b.t0, 0, hd, frame, {
        faces: "tfsS",
      });
      G.solid.box(F, o.s0 + fw, o.s1 - fw, b.t0 - fd, b.t0, o.h, hd, frame, {
        faces: "tbf",
      });
      if (H + 0.9 - hd > 0.1)
        G.solid.panel(F, "t0", o.s0, o.s1, hd, H + 0.9, b.t0, 0.02, frame);
      // entry: glass double door, frame, and a cantilevered awning in the accent colour, between the frame's blades
      const sm = (o.s0 + o.s1) / 2,
        em = clamp(sm, o.s0 + 1.4, o.s1 - 1.4);
      G.dark.panel(F, "t0", em - 1.05, em + 1.05, 0, 2.55, b.t0, 0.08, dark);
      G.glass.panel(
        F,
        "t0",
        em - 0.95,
        em + 0.95,
        0,
        2.4,
        b.t0,
        0.1,
        null,
        [3.2, 6.4],
      );
      G.acc.box(F, o.s0 + fw, o.s1 - fw, b.t0 - 2.1, b.t0, 3.15, 3.4, acc, {
        faces: "tbfsS",
      });
      // fins across the glazing, 1.2 m apart, clear of the entry
      for (let s = o.s0 + fw + 0.6; s < o.s1 - fw - 0.3; s += 1.2) {
        if (Math.abs(s - em) < 1.5) continue;
        G.solid.box(
          F,
          s - 0.06,
          s + 0.06,
          b.t0 - 0.55,
          b.t0 - 0.05,
          0,
          o.h,
          finC,
          { faces: "fsS" },
        );
      }
      // blank tenant sign on the frame head (no tenant is implied), with an accent strip
      const sw = Math.min(5, o.s1 - o.s0 - 2 * fw - 1.2);
      if (sw > 1.2 && hd - o.h > 0.6) {
        const ss0 = sm - sw / 2;
        G.solid.panel(
          F,
          "t0",
          ss0,
          ss0 + sw,
          o.h + 0.18,
          hd - 0.18,
          b.t0 - fd,
          0.02,
          white,
        );
        G.acc.panel(
          F,
          "t0",
          ss0,
          ss0 + 0.35,
          o.h + 0.18,
          hd - 0.18,
          b.t0 - fd,
          0.03,
          acc,
        );
      }
      // personal-access door on the street front of the warehouse (side-loaded) and next to the first roller door
      const paDoor = (face, at, plane) => {
        G.dark.panel(F, face, at - 0.5, at + 0.5, 0, 2.2, plane, 0.06, trim);
        G.solid.panel(
          F,
          face,
          at - 0.45,
          at + 0.45,
          0,
          2.12,
          plane,
          0.08,
          tcol("#8b9294"),
        );
        G.acc.box(F, ...hoodRect(face, at, plane, 1.4, 0.8), 2.45, 2.6, acc, {
          faces: "tbfFsS",
        });
      };
      const hoodRect = (face, at, plane, w, d) =>
        face === "t0"
          ? [at - w / 2, at + w / 2, plane - d, plane]
          : face === "s0"
            ? [plane - d, plane, at - w / 2, at + w / 2]
            : [plane, plane + d, at - w / 2, at + w / 2];
      // roller doors: frame, door curtain, head box above, bollards either side
      pl.doors.forEach((d, k) => {
        const plane = d.face === "t0" ? b.t0 : d.face === "s0" ? b.s0 : b.s1;
        G.dark.panel(
          F,
          d.face,
          d.at - d.w / 2 - 0.18,
          d.at + d.w / 2 + 0.18,
          0,
          d.h + 0.18,
          plane,
          0.04,
          trim,
        );
        G.roller.panel(
          F,
          d.face,
          d.at - d.w / 2,
          d.at + d.w / 2,
          0,
          d.h,
          plane,
          0.07,
          door,
          [d.w, 1.2],
        );
        const hr = hoodRect(d.face, d.at, plane, d.w + 0.5, 0.55);
        G.dark.box(F, ...hr, d.h + 0.2, d.h + 0.85, dark, {
          faces: "tbfFsS",
        });
        [-1, 1].forEach((sg) => {
          const a = d.at + sg * (d.w / 2 + 0.45),
            off = 0.55;
          const q =
            d.face === "t0"
              ? F.P(a, plane - off)
              : d.face === "s0"
                ? F.P(plane - off, a)
                : F.P(plane + off, a);
          INST.bollards.push([q[0], q[1], l.id]);
        });
        if (k === 0)
          paDoor(
            d.face,
            d.face === "t0"
              ? pl.left
                ? d.at - d.w / 2 - 1.6
                : d.at + d.w / 2 + 1.6
              : d.at - d.w / 2 - 1.6,
            plane,
          );
      });
      if (pl.layout === "side") {
        const at = pl.left ? o.s0 - 2.2 : o.s1 + 2.2;
        if (at > b.s0 + 1 && at < b.s1 - 1) paDoor("t0", at, b.t0);
      }
      // awning over the roller doors on larger side-loaded buildings
      if (pl.canopy && pl.doors.length) {
        const a0 = pl.doors[0].at - pl.doors[0].w / 2 - 1.5,
          a1 =
            pl.doors[pl.doors.length - 1].at +
            pl.doors[pl.doors.length - 1].w / 2 +
            1.5;
        if (pl.left)
          G.solid.box(
            F,
            b.s0 - 3.2,
            b.s0,
            a0,
            a1,
            pl.doors[0].h + 1.3,
            pl.doors[0].h + 1.55,
            tcol("#cfd2d1"),
            { faces: "tbfFs" },
          );
        else
          G.solid.box(
            F,
            b.s1,
            b.s1 + 3.2,
            a0,
            a1,
            pl.doors[0].h + 1.3,
            pl.doors[0].h + 1.55,
            tcol("#cfd2d1"),
            { faces: "tbfFS" },
          );
      }
      // roof: solar on some roofs, condenser units over the office
      if (pl.solar) {
        const s0 = b.s0 + 2,
          s1 = b.s1 - 2;
        for (let t = b.t0 + o.t1 - o.t0 + 2; t + 2 < b.t1 - 2; t += 2.6) {
          for (let s = s0; s + 1.7 <= s1; s += 1.8) {
            if ((((t - b.t0 - 4) % 6) + 6) % 6 > 4.6) continue;
            G.solar.box(F, s, s + 1.7, t, t + 2.0, H + 0.25, H + 0.42, null, {
              faces: "t",
              tile: [1.7, 2.0],
              topUV: [
                [0, 0],
                [1, 0],
                [1, 1],
                [0, 1],
              ],
            });
          }
        }
      }
      for (let k = 0; k < 2; k++) {
        const s = o.s0 + 1.5 + k * 2.2,
          t = o.t0 + 2;
        if (s + 1.4 < o.s1)
          INST.hvac.push([
            F.P(s + 0.7, t + 0.5),
            Math.atan2(F.u[1], F.u[0]),
            H + 0.15,
            l.id,
          ]);
      }
      // fences: black palisade on every boundary except the street frontage; shared boundaries once
      const P = l.poly,
        n = P.length,
        frontIdx = new Set([...pl.g.e.map((f) => f.i), ...pl.faced]);
      for (let i = 0; i < n; i++) {
        if (frontIdx.has(i)) continue;
        const a = P[i],
          c = P[(i + 1) % n],
          len = Math.hypot(c[0] - a[0], c[1] - a[1]);
        if (len < 0.5) continue;
        const key = [
          Math.round((a[0] + c[0]) * 2),
          Math.round((a[1] + c[1]) * 2),
        ].join(",");
        if (fenceDone.has(key)) continue;
        fenceDone.add(key);
        G.fence.quad(
          [a[0], 0, a[1]],
          [c[0], 0, c[1]],
          [c[0], 2.1, c[1]],
          [a[0], 2.1, a[1]],
          [-(c[1] - a[1]) / len, 0, (c[0] - a[0]) / len],
          [
            [0, 0],
            [len, 0],
            [len, 1],
            [0, 1],
          ],
        );
      }
      // a sliding gate across the hardstand at the building line, and fencing between the building and the other boundary
      if (pl.layout === "side") {
        const t = b.t0 + 0.4,
          ex = pl.sAt(t),
          a0 = pl.left ? ex[0] : pl.hs[0],
          a1 = pl.left ? pl.hs[1] : ex[1];
        const q0 = F.P(a0, t),
          q1 = F.P(a1, t);
        G.fence.quad(
          [q0[0], 0, q0[1]],
          [q1[0], 0, q1[1]],
          [q1[0], 2.1, q1[1]],
          [q0[0], 2.1, q0[1]],
          [-F.v[0], 0, -F.v[1]],
          [
            [0, 0],
            [a1 - a0, 0],
            [a1 - a0, 1],
            [0, 1],
          ],
        );
        G.dark.box(F, a0 - 0.1, a0 + 0.1, t - 0.1, t + 0.1, 0, 2.3, dark, {
          faces: "tfFsS",
        });
        G.dark.box(F, a1 - 0.1, a1 + 0.1, t - 0.1, t + 0.1, 0, 2.3, dark, {
          faces: "tfFsS",
        });
        const g0 = pl.left ? b.s1 : ex[0],
          g1 = pl.left ? ex[1] : b.s0;
        if (g1 - g0 > 0.6) {
          const p0 = F.P(g0, t),
            p1 = F.P(g1, t);
          G.fence.quad(
            [p0[0], 0, p0[1]],
            [p1[0], 0, p1[1]],
            [p1[0], 2.1, p1[1]],
            [p0[0], 2.1, p0[1]],
            [-F.v[0], 0, -F.v[1]],
            [
              [0, 0],
              [g1 - g0, 0],
              [g1 - g0, 1],
              [0, 1],
            ],
          );
        }
      }
      // downpipes on the clad walls, about every 15 m (stormwater from the box gutters behind the parapet)
      const pipe = tcol("#5c6366");
      for (let t = b.t0 + 12; t < b.t1 - 2; t += 15) {
        if (sideFace !== "s")
          G.dark.box(
            F,
            b.s0 - 0.2,
            b.s0 - 0.04,
            t - 0.08,
            t + 0.08,
            0,
            H + 0.6,
            pipe,
          );
        if (sideFace !== "S")
          G.dark.box(
            F,
            b.s1 + 0.04,
            b.s1 + 0.2,
            t - 0.08,
            t + 0.08,
            0,
            H + 0.6,
            pipe,
          );
      }
      for (let s = b.s0 + 6; s < b.s1 - 3; s += 15)
        G.dark.box(
          F,
          s - 0.08,
          s + 0.08,
          b.t1 + 0.04,
          b.t1 + 0.2,
          0,
          H + 0.6,
          pipe,
        );
      // car park: concrete kerb along the garden bed, a wheel stop in every stall
      if (pl.stalls.length) {
        const k0 = Math.min(...pl.stalls) - 1.3,
          k1 = Math.max(...pl.stalls) + 1.3;
        [
          [k0, Math.min(k1, pl.sc - pl.dw / 2)],
          [Math.max(k0, pl.sc + pl.dw / 2), k1],
        ].forEach(([a, z]) => {
          if (z - a > 0.5)
            G.solid.box(F, a, z, pl.st0 - 0.15, pl.st0, 0, 0.15, conc, {
              faces: "tfFsS",
            });
        });
        pl.stalls.forEach((m) =>
          G.solid.box(
            F,
            m - 0.85,
            m + 0.85,
            pl.st0 + 0.55,
            pl.st0 + 0.72,
            0,
            0.12,
            m === pl.accStall ? tcol("#e9c443") : conc,
            { faces: "tfFsS" },
          ),
        );
      }
      // shrubs in the frontage bed, clear of the driveway and the sign
      for (let s = pl.r.s0 + 1.2; s < pl.r.s1 - 1; s += 1.1 + R() * 0.7) {
        if (Math.abs(s - pl.sc) < pl.dw / 2 + 2.2) continue;
        const q = F.P(s, pl.r.t0 + 1.5 + (R() - 0.5) * 0.7);
        INST.shrubs.push([q[0], q[1], 0.55 + R() * 0.5, l.id, R()]);
      }
      // pylon sign beside the driveway (blank: no tenant is implied)
      {
        const s =
            pl.sc +
            (pl.sc - (pl.r.s0 + pl.r.s1) / 2 > 0
              ? -pl.dw / 2 - 1.6
              : pl.dw / 2 + 1.6),
          t = pl.r.t0 + 1.2;
        G.dark.box(F, s - 0.75, s + 0.75, t - 0.2, t + 0.2, 0, 3.6, dark, {
          faces: "tfFsS",
        });
        G.solid.box(
          F,
          s - 0.65,
          s + 0.65,
          t - 0.24,
          t + 0.24,
          1.2,
          3.4,
          white,
          { faces: "fF" },
        );
        G.acc.box(F, s - 0.65, s + 0.65, t - 0.25, t + 0.25, 3.0, 3.4, acc, {
          faces: "fF",
        });
      }
      // cars in about 60% of stalls, a truck on some hardstands
      pl.stalls.forEach((m) => {
        if (R() < 0.6) {
          const q = F.P(m, pl.st0 + 2.75);
          INST.cars.push([
            q[0],
            q[1],
            Math.atan2(F.v[1], F.v[0]) + (R() < 0.8 ? 0 : Math.PI),
            l.id,
            Math.floor(R() * 12),
          ]);
        }
      });
      if (pl.truck && pl.doors.length) {
        const d = pl.doors[Math.floor(R() * pl.doors.length)];
        if (pl.layout === "side") {
          const s = pl.left
              ? (pl.hs[0] + pl.hs[1]) / 2 - 1
              : (pl.hs[0] + pl.hs[1]) / 2 + 1,
            q = F.P(s, d.at);
          INST.trucks.push([q[0], q[1], Math.atan2(-F.v[1], -F.v[0]), l.id]);
        } else if (b.t0 - pl.r.t0 >= 14) {
          const q = F.P(d.at, b.t0 - 5.5);
          INST.trucks.push([q[0], q[1], Math.atan2(-F.v[1], -F.v[0]), l.id]);
        }
      } // front aprons under 14 m: no room for a rigid truck
      // trees along the frontage strip, clear of the driveway and sign
      for (let s = pl.r.s0 + 3; s < pl.r.s1 - 2; s += 7.5 + R() * 2) {
        if (Math.abs(s - pl.sc) < pl.dw / 2 + 3) continue;
        const q = F.P(s, pl.r.t0 + 1.6);
        INST.trees.push([q[0], q[1], 0.72 + R() * 0.18, 0, l.id]);
      }

      const grp = new THREE.Group();
      grp.userData.lot = l;
      l.grp = grp;
      Object.keys(G).forEach((k) => {
        const m = G[k].mesh(M[k]);
        if (!m) return;
        if (k === "fence") {
          m.castShadow = false;
          m.receiveShadow = false;
        }
        m.userData.lot = l;
        grp.add(m);
        if (k !== "fence" && k !== "solar" && k !== "sky") meshes.push(m);
        if (k === "roof") l.roofMesh = m;
      });
      bldGroup.add(grp);
    });
  }

  // instanced dressing: cars, trucks, bollards, trees (lots, streets, reserve, paddocks), street lights, roof units
  const instLots = [];
  function inst(geo, mat, list, place, color) {
    const m = new THREE.InstancedMesh(geo, mat, Math.max(1, list.length));
    m.count = list.length;
    if (color)
      m.instanceColor = new THREE.InstancedBufferAttribute(
        new Float32Array(Math.max(1, list.length) * 3).fill(1),
        3,
      );
    list.forEach((q, i) => {
      place(q);
      o3.updateMatrix();
      m.setMatrixAt(i, o3.matrix);
      if (color) m.setColorAt(i, tc.set(color(q, i)));
    });
    m.castShadow = m.receiveShadow = true;
    m.userData.list = list;
    m.userData.place = place;
    return m;
  }
  // hide the dressing of lots that are filtered out (or all of it with the built look off): zero-scale those instances
  function applyInst() {
    instLots.forEach((m) => {
      const L = m.userData.list,
        lotIdx = m.userData.lotIdx;
      L.forEach((q, i) => {
        const id = q[lotIdx],
          show = id < 0 || (st.bld && match(byId(id)));
        m.userData.place(q);
        if (!show) o3.scale.set(0, 0, 0);
        o3.updateMatrix();
        m.setMatrixAt(i, o3.matrix);
      });
      m.instanceMatrix.needsUpdate = true;
    });
  }
  function buildDressing() {
    const unit = new THREE.BoxGeometry(1, 1, 1),
      R = rng(5);
    const CARC = [
      "#f2f2ee",
      "#f2f2ee",
      "#e9e9e4",
      "#b9bdbf",
      "#9ea3a6",
      "#5d6366",
      "#2a2f33",
      "#1d2124",
      "#2f4566",
      "#7a1f24",
      "#40566b",
      "#c9c3b4",
    ];
    const at0 = (q) => {
      o3.position.set(q[0], 0, q[1]);
      o3.rotation.set(0, -q[2], 0);
      o3.scale.set(1, 1, 1);
    };
    // cars: a sedan and an SUV, each body drawn from a side profile (bonnet, windscreen, roof, boot, wheel arches) and
    // extruded with rounded edges; a glass cabin, roof, pillars, mirrors, grille, lights, tyres with silver hubs.
    // Front is +x. Body parts are white so they take the instance colour.
    const BX = new THREE.BoxGeometry(1, 1, 1),
      GL = "#1c252c",
      TY = "#151719",
      HUB = "#b9bdc0";
    const ext = (shape, W, bt) => {
      const g = new THREE.ExtrudeGeometry(shape, {
        depth: W - 2 * bt,
        bevelEnabled: true,
        bevelThickness: bt,
        bevelSize: bt * 0.9,
        bevelSegments: 1,
        curveSegments: 5,
      });
      g.translate(0, 0, -(W - 2 * bt) / 2);
      return g;
    };
    const shp = (f) => {
      const s = new THREE.Shape();
      f(s);
      s.closePath();
      return s;
    };
    function carParts(suv) {
      const r = suv ? 0.38 : 0.33,
        wx = suv ? 1.42 : 1.38,
        wy = r,
        L = suv ? 2.3 : 2.25,
        W = suv ? 1.86 : 1.78;
      const body = shp((s) => {
        const b = suv ? 0.36 : 0.3,
          belt = suv ? 1.1 : 0.94;
        s.moveTo(-L, b);
        s.lineTo(-L - 0.06, b + 0.25);
        if (suv) {
          s.lineTo(-L - 0.04, belt - 0.04);
          s.quadraticCurveTo(-L - 0.02, belt + 0.02, -L + 0.2, belt + 0.02);
        } else {
          s.quadraticCurveTo(-L - 0.08, belt - 0.1, -L + 0.15, belt - 0.04);
          s.lineTo(-1.5, belt);
        }
        s.lineTo(1.2, belt + 0.02);
        s.lineTo(L - 0.3, belt - 0.12);
        s.quadraticCurveTo(L + 0.05, belt - 0.18, L + 0.05, b + 0.25);
        s.lineTo(L - 0.05, b);
        s.lineTo(wx + r + 0.04, b);
        s.absarc(wx, wy, r + 0.06, 0, Math.PI, false);
        s.lineTo(-wx + r + 0.06, b);
        s.absarc(-wx, wy, r + 0.06, 0, Math.PI, false);
        s.lineTo(-L, b);
      });
      const cab = suv
        ? shp((s) => {
            s.moveTo(-L + 0.1, 1.08);
            s.lineTo(-L + 0.22, 1.62);
            s.lineTo(0.3, 1.68);
            s.quadraticCurveTo(0.62, 1.64, 1.28, 1.1);
          })
        : shp((s) => {
            s.moveTo(-1.62, 0.93);
            s.quadraticCurveTo(-1.25, 1.33, -0.95, 1.38);
            s.lineTo(0.2, 1.41);
            s.quadraticCurveTo(0.55, 1.38, 1.18, 0.95);
          });
      const top = suv ? 1.72 : 1.45,
        rx0 = suv ? -L + 0.3 : -0.9,
        rx1 = suv ? 0.28 : 0.2,
        TYR = new THREE.CylinderGeometry(r, r, 0.24, 16),
        HB = new THREE.CylinderGeometry(r * 0.58, r * 0.58, 0.25, 12);
      return [
        [ext(body, W, 0.07), [0, 0, 0], [1, 1, 1], "#ffffff"],
        [ext(cab, W - 0.2, 0.05), [0, 0, 0], [1, 1, 1], GL],
        [
          BX,
          [(rx0 + rx1) / 2, top - 0.02, 0],
          [rx1 - rx0, 0.05, W - 0.36],
          "#ffffff",
        ], // roof panel
        [
          BX,
          [suv ? -0.45 : -0.32, (top + (suv ? 1.1 : 0.94)) / 2, 0],
          [0.13, top - (suv ? 1.1 : 0.94) - 0.02, W - 0.17],
          "#ffffff",
        ], // B-pillars
        ...[1, -1].map((z) => [
          BX,
          [suv ? 1.05 : 0.95, suv ? 1.18 : 1.0, z * (W / 2 + 0.06)],
          [0.2, 0.1, 0.12],
          "#ffffff",
        ]), // mirrors
        [
          BX,
          [L + 0.06, suv ? 0.7 : 0.52, 0],
          [0.05, suv ? 0.22 : 0.14, W * 0.5],
          "#2a2d2f",
        ], // grille
        ...[1, -1].map((z) => [
          BX,
          [L + 0.03, suv ? 0.9 : 0.72, z * W * 0.33],
          [0.06, 0.12, 0.34],
          "#f3f1e8",
        ]), // headlights
        ...[1, -1].map((z) => [
          BX,
          [-L - 0.07, suv ? 0.98 : 0.8, z * W * 0.34],
          [0.06, 0.14, 0.32],
          "#a3201e",
        ]), // tail lights
        ...(suv
          ? [1, -1].map((z) => [
              BX,
              [-0.9, top + 0.04, z * 0.62],
              [1.9, 0.04, 0.05],
              "#2a2d2f",
            ])
          : []), // roof rails
        ...[
          [wx, 1],
          [wx, -1],
          [-wx, 1],
          [-wx, -1],
        ].flatMap(([x, z]) => [
          [
            TYR,
            [x, wy, z * (W / 2 - 0.12)],
            [1, 1, 1],
            TY,
            [Math.PI / 2, 0, 0],
          ],
          [
            HB,
            [x, wy, z * (W / 2 - 0.11)],
            [1, 1, 1],
            HUB,
            [Math.PI / 2, 0, 0],
          ],
        ]),
      ];
    }
    const sedanGeo = mergeParts(carParts(false)),
      suvGeo = mergeParts(carParts(true));
    const isSUV = (q) => (q[4] + Math.round(Math.abs(q[0]))) % 3 === 0; // about a third are SUVs
    // a rigid truck: cab with windscreen, box body, chassis, six wheels
    const WT = new THREE.CylinderGeometry(0.5, 0.5, 0.32, 14);
    const truckGeo = mergeParts([
      [BX, [0, 0.78, 0], [9.0, 0.32, 2.0], "#2a2f33"],
      [BX, [3.45, 1.95, 0], [2.1, 2.2, 2.4], "#f1f1ed"],
      [BX, [4.51, 2.35, 0], [0.04, 0.95, 2.15], GL],
      [BX, [3.75, 2.4, 0], [1.1, 0.75, 2.42], GL],
      [BX, [4.52, 1.1, 0], [0.06, 0.35, 2.3], "#3a4044"],
      [BX, [-0.95, 2.45, 0], [6.7, 2.75, 2.5], "#e4e5e1"],
      [BX, [-4.31, 2.45, 0], [0.04, 2.6, 2.4], "#cfd1cd"],
      ...[
        [3.3, 1.02],
        [3.3, -1.02],
        [-2.1, 1.02],
        [-2.1, -1.02],
        [-3.25, 1.02],
        [-3.25, -1.02],
      ].map(([x, z]) => [WT, [x, 0.5, z], [1, 1, 1], TY, [Math.PI / 2, 0, 0]]),
    ]);
    // street traffic: a few cars along Vineyard Road and Coimadai Road (lot index -1: always shown)
    const vy = D.context.vineyard;
    for (let i = 2; i < vy.length - 2; i += 3) {
      const a = vy[i],
        b2 = vy[i + 1],
        ang = Math.atan2(b2[1] - a[1], b2[0] - a[0]),
        nx = -Math.sin(ang),
        nz = Math.cos(ang),
        s = R() < 0.5 ? 1 : -1;
      INST.cars.push([
        a[0] + nx * 1.9 * s,
        a[1] + nz * 1.9 * s,
        s > 0 ? ang : ang + Math.PI,
        -1,
        Math.floor(R() * 12),
      ]);
    }
    for (let X = -520; X < 250; X += 70 + R() * 60) {
      const s = R() < 0.5 ? 1 : -1,
        ang = Math.atan(D.context.coimadai.slope);
      INST.cars.push([
        X,
        coimZ(X) + 1.9 * s,
        s > 0 ? ang + Math.PI : ang,
        -1,
        Math.floor(R() * 12),
      ]);
    }
    const carMat = std(0xffffff, {
      vertexColors: true,
      roughness: 0.28,
      metalness: 0.35,
      envMapIntensity: 1.1,
    });
    const cars = [
      inst(
        sedanGeo,
        carMat,
        INST.cars.filter((q) => !isSUV(q)),
        at0,
        (q) => CARC[q[4]],
      ),
      inst(suvGeo, carMat, INST.cars.filter(isSUV), at0, (q) => CARC[q[4]]),
    ];
    const trucks = [
      inst(
        truckGeo,
        std(0xffffff, {
          vertexColors: true,
          roughness: 0.45,
          metalness: 0.15,
          envMapIntensity: 0.8,
        }),
        INST.trucks,
        at0,
      ),
    ];
    // shrubs: low, rounded, a few greens
    const shrubGeo = new THREE.IcosahedronGeometry(0.62, 1);
    shrubGeo.computeVertexNormals();
    const shrubs = inst(
      shrubGeo,
      lam(0xffffff),
      INST.shrubs,
      (q) => {
        o3.position.set(q[0], 0.32 * q[2], q[1]);
        o3.rotation.set(0, q[4] * 6, 0);
        o3.scale.set(q[2], q[2] * 0.75, q[2]);
      },
      (q) =>
        ["#5f7d45", "#6d8a4b", "#4f6e3f", "#7c8f52", "#8a7f4a"][
          Math.floor(q[4] * 5)
        ],
    );
    const boll = inst(
      new THREE.CylinderGeometry(0.1, 0.1, 1, 8),
      lam(0xe0b12c),
      INST.bollards,
      (q) => {
        o3.position.set(q[0], 0.6, q[1]);
        o3.rotation.set(0, 0, 0);
        o3.scale.set(1, 1.2, 1);
      },
    );
    const hv = inst(unit, lam(0xc9cccb), INST.hvac, (q) => {
      o3.position.set(q[0][0], q[2] + 0.55, q[0][1]);
      o3.rotation.set(0, -q[1], 0);
      o3.scale.set(1.6, 1.1, 0.9);
    });

    // street trees in the nature strips, kept off crossovers; street lights every ~40 m on alternate sides
    const r = D.rasters.estate,
      cv = document.createElement("canvas");
    cv.width = r.w;
    cv.height = r.h;
    const cx = cv.getContext("2d");
    const img = estImgRef;
    let px = null;
    if (img) {
      cx.drawImage(img, 0, 0);
      px = cx.getImageData(0, 0, r.w, r.h).data;
    }
    const cls = (x, z) => {
      if (!px) return null;
      const i = Math.round((x - r.x0) / r.mpp),
        j = Math.round((z - r.z0) / r.mpp);
      if (i < 0 || j < 0 || i >= r.w || j >= r.h) return null;
      const k = (j * r.w + i) * 4;
      return px[k + 3] < 100 ? null : px[k] + "," + px[k + 1] + "," + px[k + 2];
    };
    const STRIP = "147,176,113",
      PATH = "217,214,204",
      ROADC = "95,102,107";
    D.gutters.forEach((l, li) => {
      let run = 0;
      for (let i = 0; i < l.length - 1; i++) {
        const a = l[i],
          b2 = l[i + 1],
          len = Math.hypot(b2[0] - a[0], b2[1] - a[1]);
        if (!len) continue;
        const tx = (b2[0] - a[0]) / len,
          tz = (b2[1] - a[1]) / len;
        for (let d = (12 - (run % 12)) % 12; d < len; d += 12) {
          const x0 = a[0] + tx * d,
            z0 = a[1] + tz * d;
          for (const sg of [1, -1]) {
            const x = x0 - tz * sg * 2.6,
              z = z0 + tx * sg * 2.6;
            if (
              cls(x, z) === STRIP &&
              cls(x0 - tz * sg * 0.8, z0 + tx * sg * 0.8) !== ROADC
            ) {
              INST.trees.push([x, z, 0.75 + R() * 0.18, 0, -1]);
              break;
            }
          }
        }
        run += len;
      }
    });
    let li = 0;
    D.gutters.forEach((l) => {
      let run = 0,
        side = li++ % 2;
      for (let i = 0; i < l.length - 1; i++) {
        const a = l[i],
          b2 = l[i + 1],
          len = Math.hypot(b2[0] - a[0], b2[1] - a[1]);
        if (!len) continue;
        const tx = (b2[0] - a[0]) / len,
          tz = (b2[1] - a[1]) / len;
        for (let d = (40 - (run % 40)) % 40; d < len; d += 40) {
          const x0 = a[0] + tx * d,
            z0 = a[1] + tz * d;
          for (const sg of [1, -1]) {
            const x = x0 - tz * sg * 1.0,
              z = z0 + tx * sg * 1.0,
              c = cls(x, z);
            if (c === STRIP || c === PATH) {
              if (side) INST.lights.push([x, z, Math.atan2(-tx * sg, tz * sg)]);
              side ^= 1;
              break;
            }
          }
        }
        run += len;
      }
    });
    licenseTrees(R).forEach((q) => INST.trees.push(q)); // v3.3: License Road nature strip
    // reserve: scattered trees, denser at the edges
    const RV = D.reserves.main.poly,
      rxs = RV.map((p) => p[0]),
      rzs = RV.map((p) => p[1]),
      RC = centroid(RV); // RC: the reserve label (57.6 x 9 m) is kept clear of trees
    for (let i = 0, made = 0; i < 900 && made < 70; i++) {
      const x = Math.min(...rxs) + R() * (Math.max(...rxs) - Math.min(...rxs)),
        z = Math.min(...rzs) + R() * (Math.max(...rzs) - Math.min(...rzs));
      if (!inPoly(x, z, RV)) continue;
      const e = polyDist(x, z, RV);
      if (e < 3 || (e > 14 && R() < 0.8)) continue;
      if (Math.abs(x - RC[0]) < 33 && z - RC[1] > -7 && z - RC[1] < 14)
        continue;
      made++;
      INST.trees.push([x, z, 0.95 + R() * 0.4, 1, -1]);
    }
    // paddock clumps outside the estate
    for (let i = 0, made = 0; i < 500 && made < 30; i++) {
      const x = -650 + R() * 1300,
        z = -480 + R() * 940;
      if (x > -300 && x < 340 && z > -240 && z < 185) continue;
      if (
        Math.abs(z - coimZ(x)) < 25 ||
        (z < ZL(x) + 30 && x < 200) ||
        (x > 300 && z < 40)
      )
        continue;
      made++;
      const n = 2 + Math.floor(R() * 5);
      for (let j = 0; j < n; j++)
        INST.trees.push([
          x + (R() - 0.5) * 26,
          z + (R() - 0.5) * 26,
          1.1 + R() * 0.7,
          1,
          -1,
        ]);
    }
    // a clustered crown: a main mass and three smaller lobes, lit from above (lighter top, darker underside)
    const IC = new THREE.IcosahedronGeometry(1, 1),
      crownGeo = mergeParts([
        [IC, [0, 0, 0], [2.0, 1.8, 2.0], "#ffffff"],
        [IC, [1.1, -0.35, 0.5], [1.35, 1.25, 1.35], "#e6ebe1"],
        [IC, [-0.9, -0.25, 0.9], [1.3, 1.2, 1.3], "#dfe5da"],
        [IC, [-0.2, 0.55, -1.0], [1.3, 1.2, 1.3], "#f4f6f0"],
        [IC, [0.3, -0.9, -0.2], [1.5, 0.9, 1.5], "#c9d1c3"],
      ]);
    const trunkP = (q) => {
      const s = q[2];
      o3.position.set(q[0], 1.4 * s, q[1]);
      o3.rotation.set(0, q[0] * 1.7, 0);
      o3.scale.set(s, s, s);
    };
    const crownP = (q) => {
      const s = q[2];
      o3.position.set(q[0], 4.2 * s, q[1]);
      o3.rotation.set(0, q[1] * 1.3, 0);
      o3.scale.set(s, s * (q[3] ? 1.2 : 1.05), s);
    };
    const trunk = inst(
      new THREE.CylinderGeometry(0.18, 0.26, 2.8, 6),
      lam(0x6b5a48),
      INST.trees,
      trunkP,
    );
    const crown = inst(
      crownGeo,
      lam(0xffffff, { vertexColors: true }),
      INST.trees,
      crownP,
      (q, i) =>
        q[3]
          ? tc
              .setHSL(
                0.2 + ((i * 37) % 7) * 0.009,
                0.26 + ((i * 13) % 5) * 0.02,
                0.3 + ((i * 7) % 6) * 0.012,
              )
              .getStyle()
          : tc
              .setHSL(
                0.27 + ((i * 11) % 5) * 0.008,
                0.4 + ((i * 17) % 6) * 0.02,
                0.33 + ((i * 5) % 7) * 0.01,
              )
              .getStyle(),
    );
    const pole = inst(
      new THREE.CylinderGeometry(0.09, 0.13, 9, 6),
      lam(0x8c9396),
      INST.lights,
      (q) => {
        o3.position.set(q[0], 4.5, q[1]);
        o3.rotation.set(0, 0, 0);
        o3.scale.set(1, 1, 1);
      },
    );
    const head = inst(unit, lam(0x5b6266), INST.lights, (q) => {
      o3.position.set(
        q[0] + Math.cos(q[2]) * 1.1,
        8.95,
        q[1] + Math.sin(q[2]) * 1.1,
      );
      o3.rotation.set(0, -q[2], 0);
      o3.scale.set(2.2, 0.18, 0.5);
    });
    scene.add(...cars, ...trucks, shrubs, boll, hv, trunk, crown, pole, head);
    // per-lot instances follow the filters and the built look
    [
      [cars[0], 3],
      [cars[1], 3],
      [trucks[0], 3],
      [shrubs, 3],
      [boll, 2],
      [hv, 3],
      [trunk, 4],
      [crown, 4],
    ].forEach(([m, k]) => {
      m.userData.lotIdx = k;
      instLots.push(m);
    });
  }
  let estImgRef = null;

  /* ---------- labels ---------- */
  function buildLabels() {
    if (labGroup.children.length) return;
    lots.forEach((l) => {
      const s = pinSprite(String(l.id), lotCol(l), 9.5);
      l.label = s;
      labGroup.add(s);
    });
    // stage view: a tag per stage, floating over the area-weighted centre of its lots
    [1, 2, 3, 4, 5].forEach((k) => {
      const ls = lots.filter((l) => l.stage === k),
        A = ls.reduce((a, l) => a + l.area, 0);
      const s = pinSprite("Stage " + k, STG[k], 12.5);
      s.userData.stageTag = k;
      s.userData.at = [
        ls.reduce((a, l) => a + l.c[0] * l.area, 0) / A,
        ls.reduce((a, l) => a + l.c[1] * l.area, 0) / A,
      ];
      s.visible = st.stg;
      labGroup.add(s);
    });
    placeLabels();
    const g = (t, x, z, ang, h) =>
      labGroup.add(
        groundText(t, x, z, ang, h, {
          px: 56,
          weight: 500,
          color: "#3d4447",
          halo: "#e8e9e4cc",
          y: 0.6,
        }),
      );
    g("Reserve 1.890 ha", ...centroid(D.reserves.main.poly), 0, 9);
    g("License Road", -120, ZL(-120), Math.atan(-0.1707), 9);
    const vy = D.context.vineyard,
      vm = vy[11],
      vn = vy[13];
    g(
      "Vineyard Road",
      vm[0] + 16,
      vm[1] + 8,
      Math.atan2(vn[1] - vm[1], vn[0] - vm[0]),
      9,
    );
    g(
      "Diggers Rest-Coimadai Road",
      -40,
      coimZ(-40) + 16,
      Math.atan(D.context.coimadai.slope),
      9,
    );
    g("Road 13", 270, -5, Math.atan2(60, 6.25), 4.6); // the plan's name for the east estate road
    paint();
  }
  function placeLabels() {
    labGroup.children.forEach((s) => {
      if (s.userData.stageTag) {
        s.position.set(s.userData.at[0], st.bld ? 24 : 12, s.userData.at[1]);
        s.visible = st.stg;
      }
    });
    lots.forEach((l) => {
      if (!l.label) return;
      const a = l.plan
        ? l.plan.P(
            (l.plan.b.s0 + l.plan.b.s1) / 2,
            (l.plan.b.t0 + l.plan.b.t1) / 2,
          )
        : l.c;
      l.label.position.set(a[0], st.bld ? l.plan.H + 1.4 : 0.6, a[1]);
    });
  }

  /* ---------- picking, hover, selection ---------- */
  const ray = new THREE.Raycaster(),
    ndc = new THREE.Vector2();
  let down = null;
  function pick(e) {
    const r = canvas.getBoundingClientRect();
    ndc.set(
      ((e.clientX - r.left) / r.width) * 2 - 1,
      (-(e.clientY - r.top) / r.height) * 2 + 1,
    );
    ray.setFromCamera(ndc, camera);
    const hits = ray.intersectObjects(
      meshes.filter(
        (m) =>
          m.userData.lot &&
          (m.parent === padGroup || (st.bld && m.parent.visible)),
      ),
      false,
    );
    for (const h of hits)
      if (h.object.userData.lot) return h.object.userData.lot;
    return null;
  }
  function onMove(e) {
    if (down) return;
    const p = pick(e),
      ok = p && match(p) ? p : null;
    setHover(ok);
    const tip = $("#tip");
    if (ok) {
      const r = stage.getBoundingClientRect();
      tip.style.display = "block";
      tip.style.left = e.clientX - r.left + "px";
      tip.style.top = e.clientY - r.top + "px";
      tip.innerHTML = `Lot ${ok.id}<span>${fmt(ok.area)} m² · ${ok.status === "available" ? money(ok.price) : STATUS[ok.status]}</span>`;
    } else tip.style.display = "none";
    canvas.classList.toggle("pointing", !!ok);
  }
  function setHover(p) {
    if (st.hover === p) return;
    st.hover = p;
    if (!p) {
      $("#tip").style.display = "none";
      canvas.classList.remove("pointing");
    }
    paint();
  }
  function select(p, fly) {
    st.sel = st.sel === p ? (fly ? p : null) : p;
    drawDetail();
    drawList();
    paint();
    drawDims();
    drawPlan();
    if (
      st.sel &&
      fly &&
      gl3d &&
      scene &&
      !document.body.classList.contains("planning")
    )
      walk ? lotStreetView(st.sel) : flyTo(st.sel);
    if (st.sel) {
      const r = document.querySelector(`.row[data-id="${st.sel.id}"]`);
      if (r && !fly && !railMq.matches)
        r.scrollIntoView({ block: "nearest" });
      track("select", { lot: st.sel.id, status: st.sel.status });
    }
    if (!document.body.classList.contains("spin")) {
      const want = st.sel ? "#lot-" + st.sel.id : "";
      if (location.hash !== want) {
        try {
          want
            ? location.replace(want)
            : history.replaceState(
                null,
                "",
                location.pathname + location.search,
              );
        } catch (_) {}
      }
    }
  }
  addEventListener("hashchange", () => {
    const h = location.hash.match(/^#lot-(\d+)$/),
      p = h && byId(+h[1]);
    if (p && st.sel !== p) select(p, true);
    else if (!location.hash && st.sel) select(null);
  });
  function overlay(old, p, color, op) {
    if (old) {
      scene.remove(old);
      old.geometry.dispose();
      old.material.dispose();
    }
    if (!p) return null;
    const m = flat(
      p.poly,
      0.2,
      new THREE.MeshBasicMaterial({
        color,
        transparent: true,
        opacity: op,
        depthWrite: false,
        polygonOffset: true,
        polygonOffsetFactor: -4,
      }),
    );
    m.receiveShadow = false;
    m.renderOrder = 4;
    scene.add(m);
    return m;
  }
  function paint() {
    if (!gl3d || !scene) return;
    lots.forEach((l) => {
      const on = match(l);
      l.pad.visible = !st.bld;
      l.pad.material = !on
        ? MATS.padDim
        : st.stg
          ? MATS.stgPad[l.stage]
          : st.sta
            ? MATS.padMats[l.status]
            : MATS.padPlain;
      l.ring.material = st.stg
        ? MATS.stgRing[l.stage]
        : MATS.ringMats[l.status];
      l.ring.visible = st.bld && (st.sta || st.stg) && on && !walk;
      if (l.grp) l.grp.visible = st.bld && on;
      if (l.label) l.label.material.opacity = on ? 1 : 0.2;
      if (l.roofMesh) l.roofMesh.material.color.set(0xffffff);
    });
    if (bndMesh) bndMesh.visible = !walk;
    if (accGroup) accGroup.visible = st.acc && !walk;
    applyInst();
    selMesh = overlay(
      selMesh,
      walk ? null : st.sel,
      COL.sel,
      st.bld ? 0.62 : 0.75,
    );
    hovMesh = overlay(
      hovMesh,
      !walk && st.hover && st.hover !== st.sel ? st.hover : null,
      COL.hov,
      0.45,
    );
    // the selected lot's roof lights up too, so it reads with buildings on
    lots.forEach((l) => {
      if (l.roofTint) {
        l.grp.remove(l.roofTint);
        l.roofTint.geometry.dispose();
        l.roofTint = null;
      }
    });
    if (st.sel && st.bld && !walk && st.sel.grp) {
      const l = st.sel,
        b = l.plan.b,
        F = { P: l.plan.P, u: l.plan.u, v: l.plan.v },
        g = new GB();
      g.box(F, b.s0, b.s1, b.t0, b.t1, 0, l.plan.H + 1.12, null, {
        faces: "t",
      });
      const m = g.mesh(
        new THREE.MeshBasicMaterial({
          color: COL.sel,
          transparent: true,
          opacity: 0.55,
          depthWrite: false,
        }),
      );
      m.castShadow = m.receiveShadow = false;
      m.renderOrder = 5;
      l.grp.add(m);
      l.roofTint = m;
    }
  }
  function drawDims() {
    while (dimGroup.children.length) {
      const c = dimGroup.children.pop();
      c.material.map.dispose();
      c.material.dispose();
    }
    const p = st.sel;
    if (!p || !gl3d || !scene) return;
    p.edges.forEach((e) => {
      if (e.len < 4) return;
      const s = sprite("≈ " + r1(e.len) + " m", 0, {
        px: 56,
        weight: 600,
        color: "#1F2528",
        bg: COL.sel,
        depthTest: false,
        screen: 13.6,
      });
      s.position.set(e.m[0], 3.2, e.m[1]);
      s.renderOrder = 9;
      dimGroup.add(s);
    });
  }

  /* ---------- camera ---------- */
  const VIEWS = {
    overview: [
      [330, 360, 520],
      [10, 0, -10],
    ],
    top: [
      [5, 760, 1],
      [5, 0, -20],
    ],
    south: [
      [0, 200, 290],
      [5, 0, -35],
    ],
    low: [
      [175, 32, 95],
      [95, 6, 10],
    ],
  };
  let anim = null;
  function moveTo(pos, tgt, instant) {
    if (instant || reduced) {
      camera.position.copy(pos);
      controls.target.copy(tgt);
      controls.update();
      return;
    }
    anim = {
      p0: camera.position.clone(),
      t0: controls.target.clone(),
      p1: pos,
      t1: tgt,
      s: performance.now(),
      d: 750,
    };
  }
  function setView(k, instant) {
    const v = VIEWS[k];
    moveTo(new THREE.Vector3(...v[0]), new THREE.Vector3(...v[1]), instant);
  }
  function flyTo(p) {
    const tgt = new THREE.Vector3(p.c[0], 0, p.c[1]),
      off = camera.position.clone().sub(controls.target);
    off.setLength(Math.min(Math.max(off.length(), 120), 170));
    if (off.y < 70) off.y = 70;
    moveTo(tgt.clone().add(off), tgt);
  }
  function resize() {
    const w = stage.clientWidth,
      h = stage.clientHeight;
    if (!w || !h || !renderer) return;
    renderer.setSize(w, h, false);
    camera.aspect = w / h;
    camera.fov = walk ? st.wfov : w / h < 1 ? 52 : 38;
    camera.updateProjectionMatrix();
    scaleLabels();
    if (planBuilt && document.body.classList.contains("planning")) setVB();
  }
  /* ---------- street view: stand on the estate roads at eye height and look around ---------- */
  // Viewpoints are found on the plan's own pavement: points at least 3 m inside the kerb, 38 m apart, widest first.
  const EYE = 1.65;
  let spots = [],
    spotGroup = null,
    skyDome = null,
    walk = null;
  const roadClear = (x, z) => {
    let d = -1;
    D.pave.forEach((p) => {
      if (inPoly(x, z, p)) d = Math.max(d, polyDist(x, z, p));
    });
    return d;
  };
  function buildSpots() {
    const cand = [];
    for (let x = EX0 + 3; x < EX0 + EW; x += 3)
      for (let z = EZ0 + 3; z < EZ0 + EH; z += 3) {
        if (z > coimZ(x) - 12) continue;
        const d = roadClear(x, z);
        if (d >= 3) cand.push([x, z, d]);
      }
    cand.sort((a, b) => b[2] - a[2]);
    cand.forEach((c) => {
      if (spots.every((s) => Math.hypot(s[0] - c[0], s[1] - c[1]) > 38))
        spots.push([c[0], c[1]]);
    });
    spotGroup = new THREE.Group();
    spotGroup.visible = false;
    const ring = new THREE.RingGeometry(1.05, 1.45, 40).rotateX(-Math.PI / 2),
      disc = new THREE.CircleGeometry(1.05, 40).rotateX(-Math.PI / 2);
    const rm = new THREE.MeshBasicMaterial({
        color: 0xffffff,
        transparent: true,
        opacity: 0.95,
        depthWrite: false,
      }),
      dm = new THREE.MeshBasicMaterial({
        color: 0xffffff,
        transparent: true,
        opacity: 0.28,
        depthWrite: false,
      });
    // and a floating marker above each, so viewpoints down the street can be seen and clicked
    const mk = canvasTex(128, 128, (x, w) => {
      x.clearRect(0, 0, w, w);
      x.shadowColor = "rgba(0,0,0,.35)";
      x.shadowBlur = 10;
      x.beginPath();
      x.arc(64, 64, 44, 0, 7);
      x.fillStyle = "rgba(255,255,255,.35)";
      x.fill();
      x.shadowBlur = 0;
      x.lineWidth = 9;
      x.strokeStyle = "#ffffff";
      x.stroke();
      x.beginPath();
      x.arc(64, 64, 14, 0, 7);
      x.fillStyle = "#ffffff";
      x.fill();
    });
    const mm = new THREE.SpriteMaterial({
      map: mk,
      transparent: true,
      depthWrite: false,
    });
    spots.forEach((s, i) => {
      const r = new THREE.Mesh(ring, rm),
        d = new THREE.Mesh(disc, dm),
        m = new THREE.Sprite(mm);
      r.position.set(s[0], 0.12, s[1]);
      d.position.set(s[0], 0.12, s[1]);
      m.position.set(s[0], 1.3, s[1]);
      m.scale.set(1.3, 1.3, 1);
      r.renderOrder = d.renderOrder = m.renderOrder = 7;
      d.userData.spot = m.userData.spot = i;
      spotGroup.add(r, d, m);
    });
    scene.add(spotGroup);
    // the sky dome only shows at eye level (the overview keeps the page's soft backdrop)
    const m = new THREE.ShaderMaterial({
      side: THREE.BackSide,
      depthWrite: false,
      fog: false,
      vertexShader:
        "varying vec3 v; void main(){ v = normalize(position); gl_Position = projectionMatrix*modelViewMatrix*vec4(position,1.); }",
      fragmentShader:
        "varying vec3 v; void main(){ float h = max(v.y, 0.); vec3 c = mix(vec3(.89,.91,.90), vec3(.45,.63,.82), pow(h, .6)); float s = max(dot(v, normalize(vec3(-.31,.74,-.62))), 0.); c += vec3(1.,.95,.85)*pow(s, 24.)*.35; gl_FragColor = vec4(c, 1.); }",
    });
    skyDome = new THREE.Mesh(new THREE.SphereGeometry(6000, 48, 24), m);
    skyDome.visible = false;
    skyDome.renderOrder = -1;
    scene.add(skyDome);
  }
  function walkMode(on) {
    document.body.classList.toggle("walking", on);
    $("#tWalk").setAttribute("aria-pressed", on);
    spotGroup.visible = skyDome.visible = on;
    dimGroup.visible = !on && st.dim && !isClean();
    if (on) {
      Object.assign(controls, {
        minDistance: 0.05,
        maxDistance: 0.05,
        enablePan: false,
        enableZoom: false,
        rotateSpeed: -0.32,
        minPolarAngle: Math.PI * 0.24,
        maxPolarAngle: Math.PI * 0.6,
      });
      scene.fog.color.set(0xe3e7e6);
      scene.fog.near = 220;
      scene.fog.far = 1800;
    } else {
      Object.assign(controls, {
        minDistance: 25,
        maxDistance: 2400,
        enablePan: true,
        enableZoom: true,
        rotateSpeed: 1,
        minPolarAngle: 0,
        maxPolarAngle: Math.PI * 0.485,
      });
      scene.fog.color.set(0xe9e7df);
      scene.fog.near = 1500;
      scene.fog.far = 4200;
    }
    resize();
    paint();
  }
  // stand at (x, z), looking towards (lx, lz)
  function standAt(x, z, lx, lz, instant) {
    if (!walk) {
      walk = { p: camera.position.clone(), t: controls.target.clone() };
      walkMode(true);
    }
    const d = new THREE.Vector3(lx - x, 0, lz - z);
    if (d.lengthSq() < 1e-6) d.set(0, 0, -1);
    d.normalize();
    spotGroup.children.forEach(
      (c) => (c.visible = Math.hypot(c.position.x - x, c.position.z - z) > 5),
    ); // no ring under your feet
    const pos = new THREE.Vector3(x, EYE, z);
    moveTo(pos, pos.clone().addScaledVector(d, 0.05), instant);
    track("street", { x: Math.round(x), z: Math.round(z) });
  }
  function nearestSpot(x, z) {
    let best = 0,
      bd = 1e9;
    spots.forEach((s, i) => {
      const d = Math.hypot(s[0] - x, s[1] - z);
      if (d < bd) {
        bd = d;
        best = i;
      }
    });
    return spots[best];
  }
  function streetView() {
    if (walk) return;
    const f = controls.target.clone().sub(camera.position);
    f.y = 0;
    f.normalize();
    const s = nearestSpot(controls.target.x, controls.target.z);
    standAt(s[0], s[1], s[0] + f.x, s[1] + f.z);
  }
  // no street light pole within 1.6 m of the line from the eye to the building (poles close to the eye fill the view)
  const LIC_D = 10.5; // metres out from the lot boundary: in License Road's eastbound lane (7.75-12.2 m)
  const viewClear = (s, t) =>
    !INST.lights.some(
      (q) =>
        Math.hypot(q[0] - s[0], q[1] - s[1]) < 30 &&
        segDist(q[0], q[1], s, t) < 1.6,
    );
  // a lot from the street: across the road from the middle of its main frontage, looking at the building
  function lotStreetView(p) {
    const pl = p.plan,
      om = (pl.off.s0 + pl.off.s1) / 2,
      bc = pl.P(om, pl.b.t0 + 2); // look at the office front
    // v2.9: lots that front only License Road are seen from License Road in front of the office (the estate's roads are behind them)
    // v3.3: measured from the lot boundary on License Road (the layout frame's edge can sit up to 5 m inside it, which put the eye on the verge)
    if (pl.g.internal < 0.5) {
      const o = pl.P(om, pl.r.t0),
        tO = LIC ? LIC.toT(o) : null;
      for (const d of [LIC_D, LIC_D + 2, LIC_D - 2])
        for (const du of [0, 4, -4, 8, -8]) {
          const s =
            tO && tO[0] < 12
              ? LIC.at(Math.max(0, Math.min(LIC.end, tO[1] + du)), d)
              : [
                  o[0] - pl.v[0] * d + pl.u[0] * du,
                  o[1] - pl.v[1] * d + pl.u[1] * du,
                ];
          if (!lots.some((q) => inPoly(s[0], s[1], q.poly)) && viewClear(s, bc))
            return standAt(s[0], s[1], bc[0], bc[1]);
        }
    }
    // first choice: straight out from the office across the road in front of it, standing on the far side of the road
    {
      const o = pl.P(om, pl.r.t0),
        run = [];
      for (let d = 0.5; d <= 40; d += 0.5) {
        const x = o[0] - pl.v[0] * d,
          z = o[1] - pl.v[1] * d;
        if (roadClear(x, z) >= 0.8) run.push([x, z]);
        else if (run.length) break;
      }
      if (run.length >= 6) {
        const k0 = Math.floor(run.length * 0.75),
          ks = run
            .map((_, k) => k)
            .sort((a, b) => Math.abs(a - k0) - Math.abs(b - k0));
        // v2.9: step along the road until no street light pole stands in the line of sight to the office
        for (const du of [0, 3, -3, 6, -6, 9, -9])
          for (const k of ks) {
            const s = [run[k][0] + pl.u[0] * du, run[k][1] + pl.u[1] * du];
            if (roadClear(s[0], s[1]) >= 0.8 && viewClear(s, bc))
              return standAt(s[0], s[1], bc[0], bc[1]);
          }
        const s = run[k0];
        return standAt(s[0], s[1], bc[0], bc[1]);
      }
    }
    const g = pl.g,
      P = p.poly;
    let best = null;
    g.e.forEach((f) => {
      const a = P[f.i],
        b = P[(f.i + 1) % P.length],
        L = Math.hypot(b[0] - a[0], b[1] - a[1]);
      if (!best || L > best.L) best = { a, b, L };
    });
    if (!best) return streetView();
    const m = [(best.a[0] + best.b[0]) / 2, (best.a[1] + best.b[1]) / 2];
    let nx = -(best.b[1] - best.a[1]) / best.L,
      nz = (best.b[0] - best.a[0]) / best.L;
    if (inPoly(m[0] + nx, m[1] + nz, P)) {
      nx = -nx;
      nz = -nz;
    }
    let stand = null;
    for (let d = 2; d <= 34; d += 0.5) {
      const x = m[0] + nx * d,
        z = m[1] + nz * d;
      if (roadClear(x, z) >= 1.2) stand = [x, z];
      else if (stand) break;
    }
    // v2.9: no estate pavement in front: try License Road beside the lot before the nearest viewpoint (which can be 80 m away)
    if (!stand) {
      const e = pl.groups
        .filter((x) => x.internal < 0.5)
        .sort((a, b) => b.L - a.L)[0];
      if (e) {
        const em = [(e.a[0] + e.b[0]) / 2, (e.a[1] + e.b[1]) / 2];
        for (const d of [LIC_D, LIC_D + 1, LIC_D - 1]) {
          const s = [em[0] - e.v[0] * d, em[1] - e.v[1] * d];
          if (
            !lots.some((q) => inPoly(s[0], s[1], q.poly)) &&
            viewClear(s, bc)
          ) {
            stand = s;
            break;
          }
        }
      }
    }
    if (!stand) stand = nearestSpot(m[0], m[1]);
    standAt(stand[0], stand[1], bc[0], bc[1]);
  }
  function moveToSpot(i) {
    const s = spots[i],
      f = controls.target.clone().sub(camera.position);
    f.y = 0;
    f.normalize();
    standAt(s[0], s[1], s[0] + f.x, s[1] + f.z);
  }
  function exitWalk() {
    if (!walk) return;
    const w = walk;
    walk = null;
    walkMode(false);
    moveTo(w.p, w.t);
  }
  function pickSpot(e) {
    if (!walk) return null;
    const r = canvas.getBoundingClientRect();
    ndc.set(
      ((e.clientX - r.left) / r.width) * 2 - 1,
      (-(e.clientY - r.top) / r.height) * 2 + 1,
    );
    ray.setFromCamera(ndc, camera);
    const h = ray.intersectObjects(
      spotGroup.children.filter((c) => c.userData.spot !== undefined),
      false,
    );
    return h.length ? h[0].object.userData.spot : null;
  }

  /* v3.0: shadows fitted to the view. One 4096 shadow map spread over the whole estate gave about 21 cm per texel, so up close
   shadows were blotchy. The shadow area now follows the camera: the closer you are, the smaller the area and the sharper
   the shadows (about 6 cm per texel close in); from the overview it covers the whole estate as before. The size moves in
   steps and the centre snaps to the texel grid, so shadows don't swim while you move. */
  let sunL = null,
    shadowH = 0;
  const SUN_DIR = new THREE.Vector3(-260, 620, -520).normalize(),
    SUN_X = new THREE.Vector3(0, 1, 0).cross(SUN_DIR).normalize(),
    SUN_Y = SUN_DIR.clone().cross(SUN_X);
  function fitShadow() {
    if (!sunL) return;
    const f = controls.target.clone().sub(camera.position);
    f.y = 0;
    const fl = f.length();
    if (fl > 1e-6) f.divideScalar(fl);
    else f.set(0, 0, -1);
    let c, h;
    if (walk) {
      h = 150;
      c = camera.position.clone().addScaledVector(f, 95);
    } else {
      const d = camera.position.distanceTo(controls.target);
      h = clamp(d * 2, 100, 430);
      c = controls.target.clone().addScaledVector(f, h * 0.5);
    }
    h = Math.min(
      430,
      100 *
        Math.pow(1.15, Math.ceil(Math.log(h / 100) / Math.log(1.15) - 1e-9)),
    );
    if (h >= 430) {
      h = 430;
      c = new THREE.Vector3(0, 0, 0);
    }
    c.y = 0;
    const tx = (2 * h) / sunL.shadow.mapSize.x,
      a = Math.round(c.dot(SUN_X) / tx) * tx,
      b = Math.round(c.dot(SUN_Y) / tx) * tx,
      s = c.dot(SUN_DIR);
    c = SUN_X.clone()
      .multiplyScalar(a)
      .addScaledVector(SUN_Y, b)
      .addScaledVector(SUN_DIR, s);
    sunL.target.position.copy(c);
    sunL.position.copy(c).addScaledVector(SUN_DIR, 850);
    if (h !== shadowH) {
      shadowH = h;
      const sc = sunL.shadow.camera;
      sc.left = -h;
      sc.right = h;
      sc.top = h;
      sc.bottom = -h;
      sc.updateProjectionMatrix();
      sunL.shadow.normalBias = Math.max(0.12, (0.6 * h) / 430);
    }
  }
  /* v3.0: smooth zoom. The wheel sets a goal distance and the camera eases towards it over a few frames, keeping the point
   under the cursor fixed (as map apps do), instead of jumping a step per wheel notch. Pinch zoom on touch is unchanged. */
  let zoomGoal = null,
    lastT = 0;
  const groundPlane = new THREE.Plane(new THREE.Vector3(0, 1, 0), 0);
  function wheelZoom(e) {
    if (!gl3d || !scene || e.target !== canvas || walk || !controls.enabled)
      return;
    e.preventDefault();
    e.stopPropagation();
    anim = null;
    const d = camera.position.distanceTo(controls.target),
      base = zoomGoal ? zoomGoal.d : d;
    const dy = clamp(e.deltaMode === 1 ? e.deltaY * 16 : e.deltaY, -240, 240);
    const nd = clamp(
      base * Math.exp(dy * 0.0016),
      controls.minDistance,
      controls.maxDistance,
    );
    const r = canvas.getBoundingClientRect();
    ndc.set(
      ((e.clientX - r.left) / r.width) * 2 - 1,
      (-(e.clientY - r.top) / r.height) * 2 + 1,
    );
    ray.setFromCamera(ndc, camera);
    let p = new THREE.Vector3();
    if (!ray.ray.intersectPlane(groundPlane, p)) p = controls.target.clone();
    const off = p.clone().sub(controls.target);
    if (off.length() > d * 3)
      p = controls.target.clone().add(off.setLength(d * 3));
    zoomGoal = { d: nd, p };
  }
  function stepZoom(dt) {
    if (!zoomGoal || anim) {
      zoomGoal = anim ? null : zoomGoal;
      return;
    }
    const d = camera.position.distanceTo(controls.target);
    let nd = d + (zoomGoal.d - d) * (1 - Math.exp(-dt * 14));
    if (Math.abs(zoomGoal.d - nd) < zoomGoal.d * 0.002) nd = zoomGoal.d;
    const k = nd / d,
      p = zoomGoal.p;
    camera.position.sub(p).multiplyScalar(k).add(p);
    controls.target.sub(p).multiplyScalar(k).add(p);
    controls.target.x = clamp(controls.target.x, -900, 900);
    controls.target.z = clamp(controls.target.z, -700, 700);
    if (nd === zoomGoal.d) zoomGoal = null;
  }

  function tick(now) {
    const dt = lastT ? Math.min(0.1, (now - lastT) / 1000) : 0.016;
    lastT = now;
    stepZoom(dt);
    if (anim) {
      let k = Math.min(1, (now - anim.s) / anim.d);
      k = k < 0.5 ? 2 * k * k : 1 - Math.pow(-2 * k + 2, 2) / 2;
      camera.position.lerpVectors(anim.p0, anim.p1, k);
      controls.target.lerpVectors(anim.t0, anim.t1, k);
      camera.lookAt(controls.target);
      if (k >= 1) anim = null;
    }
    if (!anim) controls.update();
    const az = Math.atan2(
      camera.position.x - controls.target.x,
      camera.position.z - controls.target.z,
    );
    $("#needle").style.transform = `rotate(${(az * 180) / Math.PI}deg)`;
    ACC_PX.value =
      (2 * Math.tan((camera.fov * Math.PI) / 360)) /
      Math.max(1, renderer.domElement.clientHeight);
    fitShadow();
    renderer.render(scene, camera);
    requestAnimationFrame(tick);
  }

  /* ---------- site plan: the plan's lot geometry in flat colour, pan and zoom, and a lot sheet ---------- */
  const PSV = $("#planSvg");
  const pathD = (poly) =>
    "M" +
    poly.map((p) => p[0].toFixed(2) + " " + p[1].toFixed(2)).join("L") +
    "Z";
  const ptsS = (l) =>
    l.map((p) => p[0].toFixed(2) + "," + p[1].toFixed(2)).join(" ");
  let pv = null,
    planBuilt = false;
  const deg = (a) => (a * 180) / Math.PI;
  function buildPlan() {
    planBuilt = true;
    const X0 = EX0 - 30,
      Z0 = EZ0 - 24,
      W = EW + 60,
      H = EH + 48;
    pv = [X0, Z0, W, H];
    const ROAD = "#2c3539",
      RES = "#21282c",
      vy = D.context.vineyard,
      rbN = D.context.rbN,
      rbS = D.context.rbS;
    const line = (l, w, c) =>
      `<polyline points="${ptsS(l)}" fill="none" stroke="${c}" stroke-width="${w}" stroke-linejoin="round" stroke-linecap="round"/>`;
    let s = `<rect x="-5000" y="-5000" width="10000" height="10000" fill="#161b1e"/>`;
    // outer roads (indicative), then the estate's road reserves and pavement from the plan
    s +=
      line(vy, D.context.vineyardW + 6, RES) +
      line(vy, D.context.vineyardW, ROAD);
    [...D.context.rbNArms, ...D.context.rbSArms].forEach(
      (a) => (s += line(a, 9, ROAD)),
    );
    s +=
      line(
        [
          [EX0 - 400, coimZ(EX0 - 400)],
          [rbS.c[0] - rbS.outer, coimZ(rbS.c[0] - rbS.outer)],
        ],
        15,
        RES,
      ) +
      line(
        [
          [EX0 - 400, coimZ(EX0 - 400)],
          [rbS.c[0] - rbS.outer, coimZ(rbS.c[0] - rbS.outer)],
        ],
        9,
        ROAD,
      );
    [rbN, rbS].forEach(
      (r) =>
        (s += `<circle cx="${r.c[0]}" cy="${r.c[1]}" r="${r.outer}" fill="${ROAD}"/><circle cx="${r.c[0]}" cy="${r.c[1]}" r="${r.island}" fill="#1e3024"/>`),
    );
    // License Road and the streets to the north and east: the plan's traced road raster, clipped as in the 3D model
    {
      const r = D.rasters.context,
        a = `${CX0},${CZ0} 205,${CZ0} 205,${(ZL(205) + 16).toFixed(1)} ${CX0},${(ZL(CX0) + 16).toFixed(1)}`,
        b = `328,${CZ0} ${CX0 + CW},${CZ0} ${CX0 + CW},30 328,30`;
      s += `<clipPath id="ctxClip"><polygon points="${a}"/><polygon points="${b}"/></clipPath><image href="${r.file}" x="${r.x0}" y="${r.z0}" width="${r.w * r.mpp}" height="${r.h * r.mpp}" preserveAspectRatio="none" clip-path="url(#ctxClip)" style="filter:brightness(.5) saturate(.6)"/>`;
    }
    D.roadReserves.forEach(
      (p) => (s += `<path d="${pathD(p)}" fill="${RES}"/>`),
    );
    D.pave.forEach((p) => (s += `<path d="${pathD(p)}" fill="${ROAD}"/>`));
    D.marks.forEach((l) => (s += line(l, 0.3, "#56636a")));
    (D.centrelines || []).forEach(
      (l) =>
        (s += `<path d="M${l.map((q) => q[0].toFixed(1) + " " + q[1].toFixed(1)).join(" L")}" fill="none" stroke="#8d989d" stroke-width=".35" stroke-dasharray="3 9" opacity=".8"/>`),
    );
    [D.reserves.main.poly, D.reserves.small.poly].forEach(
      (p) =>
        (s += `<path d="${pathD(p)}" fill="#1f3526" stroke="#355a40" stroke-width=".5"/>`),
    );
    s += `<g id="pLots"></g>`;
    // road and reserve names, sized in screen pixels (data-px)
    const t = (txt, x, z, ang, px, col, w) =>
      `<text x="${x.toFixed(1)}" y="${z.toFixed(1)}" data-px="${px}" fill="${col}" font-weight="${w || 500}" text-anchor="middle" dominant-baseline="middle" letter-spacing=".06em" transform="rotate(${deg(ang).toFixed(2)} ${x.toFixed(1)} ${z.toFixed(1)})">${txt}</text>`;
    const vm = vy[11],
      vn = vy[13],
      rc = centroid(D.reserves.main.poly);
    s +=
      t("LICENSE ROAD", -120, ZL(-120), Math.atan(-0.1707), 11, "#8d989d") +
      t(
        "VINEYARD ROAD",
        vm[0] + 14,
        vm[1] + 8,
        Math.atan2(vn[1] - vm[1], vn[0] - vm[0]),
        11,
        "#8d989d",
      );
    s +=
      t(
        "DIGGERS REST-COIMADAI ROAD",
        -40,
        coimZ(-40) + 14,
        Math.atan(D.context.coimadai.slope),
        11,
        "#8d989d",
      ) + t("Reserve 1.890 ha", rc[0], rc[1], 0, 12, "#7fa58a");
    s += t("ROAD 13", 270, -5, Math.atan2(60, 6.25), 10, "#8d989d");
    s += `<g id="pNorth"></g>`;
    PSV.innerHTML = s;
    const key = document.createElement("div");
    key.id = "planKey";
    key.innerHTML =
      '<b>Site plan</b><span>Lots from the engineering layout plan, coloured by <em id="pkBy" style="font-style:normal">status</em>.</span><span>White arrows: driveway entries (crossovers) as drawn on the plan.</span><span>Click a lot for its sheet. Scroll to zoom, drag to move.</span>';
    $("#plan2d").appendChild(key);
    // pan, zoom, pick
    let drag = null;
    PSV.addEventListener(
      "wheel",
      (e) => {
        e.preventDefault();
        const r = PSV.getBoundingClientRect(),
          m = planScale(),
          k = Math.exp(e.deltaY * 0.0015);
        const cx = pv[0] + (e.clientX - r.left - (r.width - pv[2] / m) / 2) * m,
          cz = pv[1] + (e.clientY - r.top - (r.height - pv[3] / m) / 2) * m;
        const nw = clamp(pv[2] * k, 80, (EW + 60) * 1.6),
          f = nw / pv[2];
        pv = [cx - (cx - pv[0]) * f, cz - (cz - pv[1]) * f, nw, pv[3] * f];
        setVB();
      },
      { passive: false },
    );
    PSV.addEventListener("pointerdown", (e) => {
      drag = { x: e.clientX, y: e.clientY, v: pv.slice(), moved: false };
      PSV.setPointerCapture(e.pointerId);
    });
    PSV.addEventListener("pointermove", (e) => {
      if (drag) {
        const m = planScale(),
          dx = e.clientX - drag.x,
          dy = e.clientY - drag.y;
        if (Math.hypot(dx, dy) > 4) drag.moved = true;
        if (drag.moved) {
          pv = [drag.v[0] - dx * m, drag.v[1] - dy * m, pv[2], pv[3]];
          setVB();
        }
        return;
      }
      const g = e.target.closest && e.target.closest(".lot"),
        p = g && byId(+g.dataset.id),
        tip = $("#tip");
      if (p && match(p)) {
        const r = stage.getBoundingClientRect();
        tip.style.display = "block";
        tip.style.left = e.clientX - r.left + "px";
        tip.style.top = e.clientY - r.top + "px";
        tip.innerHTML = `Lot ${p.id}<span>${fmt(p.area)} m² · ${p.status === "available" ? money(p.price) : STATUS[p.status]}</span>`;
      } else tip.style.display = "none";
    });
    PSV.addEventListener("pointerup", (e) => {
      const d = drag;
      drag = null;
      if (!d || d.moved) return;
      const el = document.elementFromPoint(e.clientX, e.clientY),
        g = el && el.closest && el.closest(".lot"),
        p = g && byId(+g.dataset.id);
      select(p && match(p) ? p : null);
    });
    PSV.addEventListener("pointerleave", () => {
      $("#tip").style.display = "none";
    });
  }
  // metres per screen pixel (the SVG keeps its aspect: the larger of the two)
  function planScale() {
    return Math.max(
      pv[2] / Math.max(1, PSV.clientWidth),
      pv[3] / Math.max(1, PSV.clientHeight),
    );
  }
  function setVB() {
    PSV.setAttribute("viewBox", pv.map((v) => v.toFixed(2)).join(" "));
    const m = planScale();
    PSV.querySelectorAll("[data-px]").forEach((t) =>
      t.setAttribute("font-size", (+t.dataset.px * m).toFixed(2)),
    );
    PSV.querySelectorAll(".ar").forEach((t) => {
      const p = byId(+t.dataset.id);
      t.style.display = p.w / m > 62 && p.d / m > 46 ? "" : "none";
    });
    // north arrow and a 50 m scale bar, bottom left, in screen pixels, kept above the dock (it wraps to two rows on smaller screens)
    const sb = PSV.getBoundingClientRect().bottom;
    let top = sb;
    [".dock", "#legend"].forEach((s) => {
      const e = document.querySelector(s);
      if (
        !e ||
        !e.offsetParent ||
        getComputedStyle(e).visibility === "hidden"
      )
        return;
      const r = e.getBoundingClientRect();
      if (r.left < 220 && r.bottom > sb - 170) top = Math.min(top, r.top);
    });
    const lift = top < sb ? sb - top + 16 : 30;
    const x = pv[0] + pv[2] / 2 - (PSV.clientWidth / 2 - 26) * m,
      z = pv[1] + pv[3] / 2 + (PSV.clientHeight / 2 - lift) * m,
      L = 50;
    $("#pNorth").innerHTML =
      `<path d="M${x} ${z - 34 * m} l${6 * m} ${14 * m} l${-6 * m} ${-4 * m} l${-6 * m} ${4 * m}z" fill="#e8e9e4"/><text x="${x}" y="${z - 40 * m}" font-size="${11 * m}" fill="#e8e9e4" text-anchor="middle" font-weight="600">N</text>` +
      `<rect x="${x - 6 * m}" y="${z}" width="${L}" height="${4 * m}" fill="#e8e9e4"/><rect x="${x - 6 * m + L / 2}" y="${z}" width="${L / 2}" height="${4 * m}" fill="#6d777b"/><text x="${x - 6 * m + L + 6 * m}" y="${z + 3 * m}" font-size="${11 * m}" fill="#c9d0d3" dominant-baseline="middle">50 m</text>`;
  }
  function drawPlan() {
    if (!document.body.classList.contains("planning")) return;
    if (!planBuilt) buildPlan();
    $("#pLots").innerHTML = lots
      .map((l) => {
        const on = match(l),
          sel = st.sel === l;
        return (
          `<g class="lot" data-id="${l.id}" opacity="${on ? 1 : 0.16}"><path d="${pathD(l.poly)}" fill="${lotCol(l)}" fill-opacity="${sel ? 1 : 0.86}" stroke="${sel ? COL.sel : "#161b1e"}" stroke-width="${sel ? 1.8 : 0.6}"/>` +
          `<text x="${l.c[0].toFixed(1)}" y="${(l.c[1] - 1).toFixed(1)}" data-px="13" fill="#fff" font-weight="700" text-anchor="middle" dominant-baseline="middle">${l.id}</text>` +
          `<text class="ar" data-id="${l.id}" x="${l.c[0].toFixed(1)}" y="${(l.c[1] + 1).toFixed(1)}" data-px="10" fill="#ffffffd0" text-anchor="middle" dominant-baseline="hanging" dy="${(0.9).toFixed(1)}em">${fmt(l.area)} m²</text></g>`
        );
      })
      .join("");
    if (st.acc)
      $("#pLots").insertAdjacentHTML(
        "beforeend",
        `<g pointer-events="none">${lots
          .map((l) =>
            lotXos(l)
              .map(
                (x) =>
                  `<path d="${arrowD(x, 1)}" fill="#fff" stroke="#161b1e" stroke-width=".45" stroke-linejoin="round" opacity="${match(l) ? 1 : 0.3}"/>`,
              )
              .join(""),
          )
          .join("")}</g>`,
      );
    const by = $("#pkBy");
    if (by) by.textContent = st.stg ? "stage" : "status";
    setVB();
    drawSheet();
  }
  function drawSheet() {
    const p = st.sel,
      sh = $("#sheet"),
      on = !!p && document.body.classList.contains("planning");
    sh.classList.toggle("on", on);
    if (!on) return;
    // the lot on its own, north up, each side labelled with its approximate length outside the boundary
    const xs = p.poly.map((q) => q[0]),
      zs = p.poly.map((q) => q[1]),
      x0 = Math.min(...xs),
      x1 = Math.max(...xs),
      z0 = Math.min(...zs),
      z1 = Math.max(...zs);
    const S = Math.max(x1 - x0, z1 - z0),
      pad = S * 0.3,
      fs = S * 0.058,
      road = new Set(p.front.map((f) => f.i)),
      n = p.poly.length;
    let g = `<path d="${pathD(p.poly)}" fill="${COL[p.status]}" fill-opacity=".22" stroke="#e8e9e4" stroke-width="${S * 0.006}"/>`;
    p.poly.forEach((a, i) => {
      if (!road.has(i)) return;
      const b = p.poly[(i + 1) % n];
      g += `<line x1="${a[0]}" y1="${a[1]}" x2="${b[0]}" y2="${b[1]}" stroke="#F15A2C" stroke-width="${S * 0.018}" stroke-linecap="round"/>`;
    });
    p.edges.forEach((e) => {
      if (e.len < 2) return;
      let dx = e.m[0] - p.c[0],
        dz = e.m[1] - p.c[1];
      const L = Math.hypot(dx, dz) || 1;
      dx /= L;
      dz /= L;
      const fd = fs * 0.8,
        x = e.m[0] + dx * fd * 1.7,
        z = e.m[1] + dz * fd * 1.7,
        txt = "≈ " + r1(e.len) + " m",
        w = fd * (0.62 * txt.length + 0.6); // side lengths: 20% smaller than v2.6
      g += `<rect x="${x - w / 2}" y="${z - fd * 0.75}" width="${w}" height="${fd * 1.5}" rx="${fd * 0.4}" fill="#2b3539"/><text x="${x}" y="${z}" font-size="${fd}" fill="#fff" text-anchor="middle" dominant-baseline="central" font-weight="600">${txt}</text>`;
    });
    lotXos(p).forEach(
      (x) =>
        (g += `<path d="${arrowD(x, S / 60)}" fill="#fff" stroke="#161b1e" stroke-width="${S * 0.006}" stroke-linejoin="round"/>`),
    );
    g += `<text x="${p.c[0]}" y="${p.c[1]}" font-size="${fs * 1.5}" fill="#fff" text-anchor="middle" dominant-baseline="central" font-weight="700">${fmt(p.area)} m²</text>`;
    const nx = x1 + pad * 0.55,
      nz = z0 - pad * 0.45;
    g += `<path d="M${nx} ${nz - fs * 1.4} l${fs * 0.55} ${fs * 1.3} l${-fs * 0.55} ${-fs * 0.35} l${-fs * 0.55} ${fs * 0.35}z" fill="#e8e9e4"/><text x="${nx}" y="${nz + fs * 0.9}" font-size="${fs * 0.8}" fill="#e8e9e4" text-anchor="middle">N</text>`;
    const list = lots.filter(match).sort((a, b) => a.id - b.id),
      k = list.indexOf(p);
    sh.innerHTML = `<div class="top"><h3>Lot ${p.id}</h3><span class="pill" style="background:${COL[p.status]};font-size:8.5px;letter-spacing:.14em;text-transform:uppercase;padding:3px 9px;font-weight:600;border-radius:100px;color:#fff">${STATUS[p.status]}</span>
<div class="nav"><button type="button" id="shPrev" aria-label="Previous lot">‹</button><button type="button" id="shNext" aria-label="Next lot">›</button></div><button type="button" class="x" id="shX" aria-label="Close">×</button></div>
    <div class="draw"><svg viewBox="${x0 - pad} ${z0 - pad} ${x1 - x0 + pad * 2} ${z1 - z0 + pad * 2}" role="img" aria-label="Lot ${p.id} outline with approximate side lengths">${g}</svg></div>
    <dl><dt>Area</dt><dd>${fmt(p.area)} m²</dd>${p.status === "available" ? `<dt>Price</dt><dd>${money(p.price)}</dd><dt>Rate</dt><dd>$${fmt(D.pricePerM2)} per m²</dd>` : ""}
<dt>Stage</dt><dd>Stage ${p.stage}</dd><dt>Road frontage</dt><dd>${frontText(p)}</dd><dt>Access</dt><dd>${accessText(p)}</dd><dt>Overall size</dt><dd>about ${fmt(Math.round(p.w))} m wide x ${fmt(Math.round(p.d))} m deep</dd><dt>Size rank</dt><dd>${ord(p.rank)} largest of ${lots.length}</dd></dl>
    <div class="acts"><button type="button" class="btn pri" id="sh3d">View in 3D</button><button type="button" class="btn" id="shSv">Street view</button><button type="button" class="btn" id="shCopy">Copy lot summary</button></div>
    <div class="fine">Orange: road frontage. Area as per the plan; side lengths are approximate (≈) and subject to survey.${p.status === "available" ? " Price as per the price list; confirm price, GST and availability with the sales team." : ""}</div>`;
    const step = (d) => {
      if (list.length && k >= 0)
        select(list[(k + d + list.length) % list.length]);
    };
    $("#shPrev").onclick = () => step(-1);
    $("#shNext").onclick = () => step(1);
    $("#shX").onclick = () => select(null);
    $("#sh3d").onclick = () => {
      planMode(false);
      if (gl3d && scene) flyTo(p);
    };
    $("#shSv").onclick = () => {
      planMode(false);
      if (gl3d && scene) lotStreetView(p);
    };
    $("#shCopy").onclick = (e) =>
      copy(summary(p), e.target, "Copy lot summary");
  }
  function planMode(on) {
    if (on && walk) {
      walk = null;
      walkMode(false);
      setView("overview", true);
    }
    document.body.classList.toggle("planning", on);
    $("#tPlan").setAttribute("aria-pressed", on);
    $("#tip").style.display = "none";
    if (on) {
      drawPlan();
      track("view", { view: "plan2d" });
    } else $("#sheet").classList.remove("on");
  }

  /* ---------- dock ---------- */
  const isClean = () => document.body.classList.contains("clean");
  document.querySelectorAll("[data-view]").forEach(
    (b) =>
      (b.onclick = () => {
        planMode(false);
        if (gl3d && scene) {
          if (walk) {
            walk = null;
            walkMode(false);
          }
          setView(b.dataset.view);
          track("view", { view: b.dataset.view });
        }
      }),
  );
  function toggle(id, key, fn, always) {
    $(id).onclick = () => {
      st[key] = !st[key];
      $(id).setAttribute("aria-pressed", st[key]);
      if (always) always(st[key]);
      if (gl3d && scene) fn(st[key]);
      track("layer", { layer: key, on: st[key] });
    };
  }
  function setBld(v) {
    st.bld = v;
    $("#sLand").setAttribute("aria-pressed", !v);
    $("#sBuilt").setAttribute("aria-pressed", v);
    document.body.classList.toggle("nobld", !v);
    if (gl3d && scene) {
      placeLabels();
      paint();
    }
    track("layer", { layer: "bld", on: v });
  }
  $("#tPlan").onclick = () =>
    planMode(!document.body.classList.contains("planning"));
  $("#sLand").onclick = () => setBld(false);
  $("#sBuilt").onclick = () => setBld(true);
  // v3.4-3.5: on phones (820 px and narrower) the Land/Built and Status/Stages switches move out of the scrolling toolbar to the top right of the view
  (() => {
    const seg = $("#gBld"),
      dock = document.querySelector(".dock"),
      first = dock.firstElementChild,
      mq = matchMedia("(max-width:820px)");
    const top = document.createElement("div");
    top.id = "topctl";
    const col = document.createElement("div");
    col.className = "group seg";
    col.id = "gCol";
    col.setAttribute("role", "group");
    col.setAttribute("aria-label", "Colour the lots by status or by stage");
    const place = () => {
      if (mq.matches) {
        if (top.parentNode !== $("#stage")) {
          $("#stage").appendChild(top);
          top.append(seg, col);
          col.append($("#tSta"), $("#tStg"));
        }
      } else if (top.parentNode) {
        first.after(seg);
        $("#tLab").before($("#tSta"), $("#tStg"));
        top.remove();
      }
    };
    // in street view the bar across the top takes that space: sit 8 px under it, whatever height it wraps to
    const wb = $("#walkbar"),
      fit = () => {
        top.style.top =
          mq.matches && wb.offsetParent
            ? wb.offsetTop + wb.offsetHeight + 8 + "px"
            : "";
      };
    const more = () =>
      dock.classList.toggle(
        "more",
        mq.matches && dock.scrollLeft + dock.clientWidth < dock.scrollWidth - 4,
      );
    if (window.ResizeObserver) new ResizeObserver(fit).observe(wb);
    new MutationObserver(fit).observe(document.body, {
      attributes: true,
      attributeFilter: ["class"],
    });
    dock.addEventListener("scroll", more, { passive: true });
    const on = () => {
      place();
      fit();
      more();
    };
    on();
    addEventListener("resize", on);
    if (mq.addEventListener) mq.addEventListener("change", on);
    else mq.addListener(on);
  })();
  const legend = $("#legend"),
    legendToggle = $("#legendToggle"),
    legendMq = matchMedia("(max-width:820px)");
  const setLegendOpen = (open) => {
    const mobileOpen = legendMq.matches && open;
    document.body.classList.toggle("legend-open", mobileOpen);
    legendToggle.setAttribute("aria-expanded", mobileOpen);
    legendToggle.setAttribute(
      "aria-label",
      mobileOpen ? "Hide map legend" : "Show map legend",
    );
    if (legendMq.matches) legend.setAttribute("aria-hidden", !mobileOpen);
    else legend.removeAttribute("aria-hidden");
  };
  legendToggle.onclick = () =>
    setLegendOpen(!document.body.classList.contains("legend-open"));
  const syncLegend = () =>
    setLegendOpen(
      legendMq.matches && document.body.classList.contains("legend-open"),
    );
  if (legendMq.addEventListener)
    legendMq.addEventListener("change", syncLegend);
  else legendMq.addListener(syncLegend);
  syncLegend();
  function colourBy(mode) {
    st.sta = mode === "status";
    st.stg = mode === "stage";
    $("#tSta").setAttribute("aria-pressed", st.sta);
    $("#tStg").setAttribute("aria-pressed", st.stg);
    document.body.classList.toggle("nostatus", !st.sta);
    document.body.classList.toggle("stgview", st.stg);
    if (gl3d && scene) {
      lots.forEach((l) => {
        if (!l.label) return;
        const s = pinSprite(String(l.id), lotCol(l), 9.5);
        labGroup.remove(l.label);
        l.label.material.map.dispose();
        l.label.material.dispose();
        l.label = s;
        labGroup.add(s);
      });
      placeLabels();
      paint();
    }
    drawPlan();
    drawList();
    track("layer", { layer: "colour", by: mode || "none" });
  }
  $("#tSta").onclick = () => colourBy(st.sta ? null : "status");
  $("#tStg").onclick = () => colourBy(st.stg ? null : "stage");
  toggle("#tLab", "lab", (v) => {
    labGroup.visible = v && !isClean();
  });
  toggle("#tDim", "dim", (v) => {
    dimGroup.visible = v && !isClean();
  });
  toggle(
    "#tAcc",
    "acc",
    (v) => {
      paint();
    },
    (v) => {
      document.body.classList.toggle("noacc", !v);
      drawPlan();
    },
  );
  function clean(v) {
    document.body.classList.toggle("clean", v);
    if (!gl3d || !scene) return;
    labGroup.visible = !v && st.lab;
    dimGroup.visible = !v && st.dim;
    if (v) setHover(null);
  }
  $("#tWalk").onclick = () => {
    planMode(false);
    if (gl3d && scene) {
      walk ? exitWalk() : streetView();
      track("view", { view: "street" });
    }
  };
  $("#walkExit").onclick = () => exitWalk();
  $("#tClean").onclick = () => {
    clean(true);
    track("layer", { layer: "clean", on: true });
  };
  $("#exitClean").onclick = () => clean(false);
  document.addEventListener("keydown", (e) => {
    if (e.key !== "Escape") return;
    if (document.body.classList.contains("legend-open")) setLegendOpen(false);
    else if (railMq.matches && railState === "full") setRailState("mid");
    else if (walk && gl3d) exitWalk();
    else if (isClean() && !document.body.classList.contains("spin"))
      clean(false);
    else if (st.sel) select(null);
  });

  function refresh() {
    if (st.sel && !match(st.sel)) {
      st.sel = null;
      drawDetail();
      drawDims();
    }
    drawList();
    paint();
    drawPlan();
  }

  drawList();
  function after() {
    /* #spin: slow turntable with no interface, for embedding as a teaser */
    if (location.hash === "#spin") {
      document.body.classList.add("spin");
      clean(true);
      if (gl3d && scene) {
        controls.enabled = false;
        controls.autoRotate = !reduced;
        controls.autoRotateSpeed = 0.5;
      }
    }
    if (!gl3d || !scene) {
      canvas.style.display = "none";
      $("#nogl").style.display = "grid";
      document.querySelector(".dock").style.display = "none";
      $("#gBld").style.display = "none";
      if ($("#topctl")) $("#topctl").style.display = "none";
      $("#compass").style.display = "none";
      $("#hint").style.display = "none";
      $("#legend").style.display = "none";
      $("#legendToggle").style.display = "none";
    }
    const m = location.hash.match(/^#lot-(\d+)$/);
    if (m && byId(+m[1])) select(byId(+m[1]), true);
  }
  if (gl3d) {
    loadImg(D.rasters.estate.file)
      .then((img) => {
        estImgRef = img;
        return build();
      })
      .then(after, (e) => {
        gl3d = false;
        console.error(e);
        scene = null;
        after();
      });
  } else after();
})();
