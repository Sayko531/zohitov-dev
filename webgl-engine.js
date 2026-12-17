/*
 * V10 Cosmic Engine
 * A single WebGL2 point-cloud draw call replaces thousands of per-point Canvas2D calls.
 * The original Canvas2D renderer remains as a graceful fallback for browsers without WebGL2.
 */
(() => {
  const canvas = document.getElementById('particlesWebGL');
  if (!canvas) return;

  const gl = canvas.getContext('webgl2', {
    alpha: true,
    antialias: false,
    depth: false,
    stencil: false,
    premultipliedAlpha: false,
    preserveDrawingBuffer: false,
    powerPreference: 'high-performance'
  });
  if (!gl) return;

  const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
  const mix = (a, b, t) => a + (b - a) * t;
  const rand = (lo, hi) => lo + Math.random() * (hi - lo);
  const TAU = Math.PI * 2;
  const reduceQuery = matchMedia('(prefers-reduced-motion: reduce)');
  const connection = navigator.connection || navigator.mozConnection || navigator.webkitConnection;
  const cores = navigator.hardwareConcurrency || 4;
  const memory = navigator.deviceMemory || 8;
  const coarse = matchMedia('(pointer: coarse)').matches;
  const narrow = Math.min(innerWidth, innerHeight) < 390;
  const lowEnd = Boolean(connection?.saveData) || narrow || cores <= 2 || memory <= 4;
  const debugRenderer = gl.getExtension('WEBGL_debug_renderer_info');
  const rendererName = debugRenderer ? String(gl.getParameter(debugRenderer.UNMASKED_RENDERER_WEBGL) || '') : '';
  const softwareRenderer = /swiftshader|llvmpipe|softpipe|software raster/i.test(rendererName);
  const discreteEntryGpu = /geforce\s*mx|\bmx\d{3}\b/i.test(rendererName);
  const midEnd = !lowEnd && (cores <= 8 || memory <= 8 || coarse || discreteEntryGpu);
  const maxTier = (lowEnd || softwareRenderer) ? 0 : 2;
  const tiers = [
    { name: 'efficient', desktop: 3200, mobile: 1450, dpr: .92, mobileDpr: .80, fps: 30, glowEvery: 140 },
    { name: 'balanced', desktop: 7600, mobile: 3200, dpr: 1.12, mobileDpr: .96, fps: 45, glowEvery: 100 },
    { name: 'ultra', desktop: 13200, mobile: 5200, dpr: 1.28, mobileDpr: 1.05, fps: 60, glowEvery: 76 }
  ];
  let tierIndex = (lowEnd || softwareRenderer) ? 0 : (midEnd ? 1 : 2);
  tierIndex = Math.min(tierIndex, maxTier);
  let tier = tiers[tierIndex];
  let width = 1, height = 1, dpr = 1, mobile = innerWidth < 720 || coarse;
  let particles = [];
  let count = 0;
  let buffers = null;
  let program = null;
  let raf = 0;
  let running = false;
  let pageVisible = !document.hidden;
  let reducedMotion = reduceQuery.matches;
  let lastRender = 0;
  let avgFrame = 16.7;
  let overloaded = 0;
  let smoothFrames = 0;
  let lastUpgradeCheck = 0;
  let pointerActive = false;
  const pointer = { x: -1000, y: -1000, tx: -1000, ty: -1000 };
  const sceneNames = ['hero','about','journey','projects','skills','focus','education','process','achievements','vision','closing'];
  const palette = {
    hero: [[82,89,99],[247,249,252],[174,184,198]],
    about: [[91,99,111],[239,242,247],[155,166,181]],
    journey: [[76,84,98],[228,233,241],[140,153,171]],
    projects: [[98,106,119],[250,251,253],[180,190,202]],
    skills: [[78,91,108],[224,231,240],[148,163,181]],
    focus: [[91,99,112],[242,245,249],[164,176,190]],
    education: [[91,100,114],[235,239,245],[155,168,185]],
    process: [[74,85,101],[229,235,243],[143,158,177]],
    achievements: [[102,110,122],[251,252,254],[181,190,203]],
    vision: [[77,90,108],[234,239,246],[151,166,184]],
    closing: [[87,96,111],[244,246,250],[168,180,196]]
  };
  const sections = [...document.querySelectorAll('[data-scene]')];
  const heroAnchor = document.getElementById('heroCosmicAnchor');
  let heroBox = null;
  let fromScene = 'hero';
  let targetScene = 'hero';
  let sceneBlend = 1;
  let sceneBlendStart = 0;
  let lastScrollMeasure = 0;
  let resizeRaf = 0;

  const vertexSource = `#version 300 es
  precision highp float;
  in vec3 aFromPosition;
  in vec3 aToPosition;
  in vec4 aP0;
  in vec4 aP1;
  in vec4 aP2;
  in vec4 aP3;
  in vec4 aP4;
  in vec4 aP5;
  uniform vec2 uResolution;
  uniform vec2 uCenter;
  uniform vec2 uBase;
  uniform vec2 uPointer;
  uniform float uPointerActive;
  uniform float uDpr;
  uniform float uTime;
  uniform float uBlend;
  uniform float uHeroAmount;
  uniform float uFromHero;
  uniform float uToHero;
  uniform float uMobile;
  uniform float uReduced;
  uniform float uProjectedShadowY;
  uniform vec3 uPaletteFrom[3];
  uniform vec3 uPaletteTo[3];
  out vec4 vColor;
  out float vVisible;
  out float vGlyph;
  out float vRotation;
  
  vec3 rampColor(vec3 c0, vec3 c1, vec3 c2, float t) {
    float q = clamp(t, 0.0, 0.9999) * 2.0;
    return q < 1.0 ? mix(c0, c1, q) : mix(c1, c2, q - 1.0);
  }
  vec3 heroPoint() {
    float phase = aP0.x;
    float phase2 = aP0.y;
    float angle0 = aP0.z;
    float radial = aP0.w;
    float u = aP1.x;
    float lane = aP1.y;
    float layer = aP1.z;
    float kind = aP2.z;
    float hAngle = aP2.w;
    float hSpeed = aP3.x;
    float starX = aP3.z;
    float starY = aP3.w;
    float starDepth = aP4.x;
    float spin = uTime * hSpeed;
    float angle = hAngle + spin;
    vec3 p = vec3(0.0);
    if (kind < .44) {
      float radius = .415 + radial * 1.18;
      float a = angle + .14 * sin(uTime * .62 + phase) + .045 * sin(angle * 3.0 + phase2);
      float turbulence = .031 * sin(a * 6.4 + uTime * 1.5 + phase) + .016 * sin(a * 13.0 - uTime * .8);
      float upperBoost = .026 * max(0.0, sin(a + .8));
      p.x = cos(a) * radius * 1.68;
      p.y = sin(a) * radius * .435 - p.x * .205 + turbulence * 1.48 + upperBoost + lane * .078;
      p.z = .25 * sin(a * 1.75 + phase) + lane * .092;
    } else if (kind < .70) {
      float radius = .358 + (radial - .5) * .045 + .008 * sin(angle * 3.2 + phase);
      float a = angle * .96 + uTime * .09;
      float asymmetry = 1.0 + .035 * sin(a * 2.0 + phase2);
      p.x = cos(a) * radius * 1.08 * asymmetry;
      p.y = sin(a) * radius * .94 - p.x * .022;
      p.z = .12 * sin(a * 2.1 + phase);
    } else if (kind < .81) {
      float radius = .48 + radial * .29;
      float a = hAngle + spin * .31;
      float side = lane >= 0.0 ? -1.0 : 1.0;
      float ellipseX = cos(a) * radius * 1.29;
      float arch = sqrt(max(.018, 1.0 - pow(cos(a), 2.0)));
      float bentArc = .285 + arch * radius * .48;
      p.x = ellipseX;
      p.y = side * bentArc - p.x * .028 + .012 * sin(a * 4.0 + phase);
      p.z = side * (.18 + .11 * sin(a * 2.0 + phase));
    } else if (kind < .965) {
      p.x = u * 1.10;
      float band = (uMobile > .5 ? .038 : .060) * sin(layer * .8 + phase);
      p.y = .155 - p.x * .225 + band * 1.42 + (uMobile > .5 ? .032 : .052) * sin(p.x * 8.8 + uTime * 1.6 + phase) + lane * (uMobile > .5 ? .072 : .098);
      p.z = .39 + .14 * sin(angle * 1.35 + phase2);
    } else if (kind < .995) {
      float radius = 1.12 + radial * 1.02;
      float a = angle * .84 + uTime * hSpeed * .42;
      float wisp = .045 * sin(a * 3.8 + phase + uTime * .8);
      p.x = cos(a) * radius * 1.47;
      p.y = sin(a) * radius * .345 - p.x * .175 + wisp;
      p.z = .31 * sin(a * 1.4 + phase2);
    } else {
      p.x = starX * 1.18;
      p.y = starY * 1.08;
      p.z = starDepth + .035 * sin(uTime * .25 + phase);
    }
    bool front = kind >= .81 && kind < .965;
    float shadowDistance = length(vec2(p.x / .365, p.y / .365));
    if (!front && shadowDistance < 1.095) p.xy *= 1.095 / max(.001, shadowDistance);
    return p;
  }
  void main() {
    float phase = aP0.x;
    float radial = aP0.w;
    float lane = aP1.y;
    float layer = aP1.z;
    float tint = aP1.w;
    float pointSize = aP2.x;
    float speed = aP2.y;
    float kind = aP2.z;
    float time = uTime;
    vec3 hero = heroPoint();
    float floatingFrame = step(.5, aP5.w);
    vec3 fromP = mix(aFromPosition, hero, uFromHero * (1.0 - floatingFrame));
    vec3 toP = mix(aToPosition, hero, uToHero * (1.0 - floatingFrame));
    vec3 p = mix(fromP, toP, uBlend);
    float burst = sin(3.14159265 * uBlend) * (1.0 - uReduced);
    float transitionAngle = aP5.x + uBlend * 5.183;
    float transitionRadius = burst * .105 * aP5.y;
    p.x += cos(transitionAngle) * transitionRadius;
    p.y += sin(transitionAngle) * transitionRadius * .72;
    p.z += sin(transitionAngle * 1.4) * transitionRadius * .5;
    float nebulaFlow = (uToHero < .5 && uFromHero < .5 && uBlend < .5 && floatingFrame < .5) ? 1.0 : 0.0;
    float drift = time * speed;
    if (floatingFrame > .5) {
      // Keep each dotted triangle coherent: all its edge points share a gentle group motion.
      float framePhase = aP4.z * 1.17;
      p.x += .010 * sin(time * .36 + framePhase);
      p.y += .013 * cos(time * .31 + framePhase);
      p.z += .045 * sin(time * .27 + framePhase);
    } else {
      p.x += cos(drift * .48 + aP0.y) * .009;
      p.y += sin(time * .64 + layer * .57 + p.x * 1.9) * .018;
      p.y += .008 * sin(drift + aP0.y);
      p.z += cos(time * .63 + aP0.y + p.y * 2.2) * .012;
      p.y += nebulaFlow * .036 * sin((drift * .42 + phase + aP4.z * 1.3) * 1.18);
      p.x += nebulaFlow * .045 * cos(drift * .42 + phase + aP4.z * 1.3);
      p.z += nebulaFlow * .032 * sin(drift * .42 + phase + aP4.z * 1.3 + aP0.y * .8);
    }

    vec2 pointerNorm = uPointerActive > .5 ? (uPointer / max(uResolution, vec2(1.0)) - .5) : vec2(0.0);
    float rotationY = time * .19 + pointerNorm.x * .12;
    float rotationX = sin(time * .38) * .045 + pointerNorm.y * .06;
    float cy = cos(rotationY), sy = sin(rotationY);
    float cx = cos(rotationX), sx = sin(rotationX);
    float rx = p.x * cy - p.z * sy;
    float rz = p.x * sy + p.z * cy;
    float ry = p.y * cx - rz * sx;
    float depth = p.y * sx + rz * cx;
    float perspective = 1.0 + depth * .19;
    vec2 pixel = uCenter + vec2(rx * uBase.x, ry * uBase.y) * perspective;
    if (floatingFrame > .5) {
      pixel = vec2(uResolution.x * .5 + rx * uResolution.x * .39, uResolution.y * .5 + ry * uResolution.y * .33);
    }
    if (uPointerActive > .5 && uMobile < .5) {
      vec2 delta = uPointer - pixel;
      float dist2 = dot(delta, delta);
      if (dist2 < 230.0 * 230.0 && dist2 > 1.0) {
        float dist = sqrt(dist2);
        float falloff = 1.0 - dist / 230.0;
        float strength = falloff * falloff * 19.0;
        vec2 normal = delta / dist;
        vec2 curl = vec2(-normal.y, normal.x) * strength * .38;
        pixel += normal * strength + curl;
      }
    }
    float inHero = uHeroAmount;
    bool frontDisk = kind >= .81 && kind < .965;
    if (inHero > .35 && floatingFrame < .5) {
      float hx = (pixel.x - uCenter.x) / max(1.0, uBase.x * .365);
      float hy = (pixel.y - uCenter.y) / max(1.0, uBase.y * uProjectedShadowY);
      float horizon = length(vec2(hx, hy));
      float laneMask = abs(hy - (.53 - .28 * hx));
      bool foregroundLane = frontDisk && laneMask < (uMobile > .5 ? .23 : .19);
      if (horizon < .985 && !foregroundLane) {
        gl_Position = vec4(3.0, 3.0, 0.0, 1.0);
        gl_PointSize = 0.0;
        vVisible = 0.0;
        vColor = vec4(0.0);
        vGlyph = 0.0;
        vRotation = 0.0;
        return;
      }
    }
    float heroOn = step(.35, inHero) * (1.0 - floatingFrame);
    float diskPoint = step(kind, .44);
    float ringPoint = step(.44, kind) * (1.0 - step(.81, kind));
    float innerHot = heroOn * diskPoint * (1.0 - radial);
    float diskEnergy = mix(1.0, 2.18 + innerHot * 1.28, heroOn * diskPoint);
    float rimBoost = mix(1.0, mix(1.52, 2.48, step(.81, kind)), heroOn * ringPoint);
    rimBoost = mix(rimBoost, uMobile > .5 ? 1.56 : 2.22, heroOn * step(.81, kind) * (1.0 - step(.965, kind)));
    float starBoost = mix(1.0, .62, heroOn * step(.995, kind));
    float flicker = 1.0;
    if (heroOn > .5 && (kind < .44 || (kind >= .81 && kind < .965))) flicker = .86 + .14 * sin(time * 2.7 + phase) * aP3.y;
    float ambientCore = exp(-dot(p.xy, p.xy) * 2.65) * (1.0 - heroOn) * (1.0 - floatingFrame);
    float alpha = clamp((.44 + (depth + 1.0) * .34) * rimBoost * diskEnergy * starBoost * flicker * (.76 + ambientCore * .72), .10, 1.0);
    vec3 fromColor = rampColor(uPaletteFrom[0], uPaletteFrom[1], uPaletteFrom[2], tint);
    vec3 toColor = rampColor(uPaletteTo[0], uPaletteTo[1], uPaletteTo[2], tint);
    vec3 color = mix(fromColor, toColor, uBlend);
    color = mix(color, vec3(.96, .97, .99), ambientCore * .38);
    float glyphBoost = mix(1.0, 1.48, step(.58, aP5.z) * (1.0 - heroOn));
    float frameBoost = mix(1.0, 2.02, floatingFrame);
    float pxSize = pointSize * (1.0 + depth * .30) * (uMobile > .5 ? 1.12 : 1.38) * rimBoost * mix(1.0, 1.58, heroOn * diskPoint) * glyphBoost * frameBoost;
    vColor = vec4(color, alpha);
    vVisible = 1.0;
    vGlyph = mix(aP5.z, 0.0, max(heroOn * .92, floatingFrame));
    vRotation = aP0.z + aP0.x * .31;
    gl_Position = vec4((pixel.x / uResolution.x) * 2.0 - 1.0, 1.0 - (pixel.y / uResolution.y) * 2.0, 0.0, 1.0);
    gl_PointSize = clamp(pxSize * uDpr * 1.48, 1.0, 13.0);
  }`;

  const fragmentSource = `#version 300 es
  precision highp float;
  in vec4 vColor;
  in float vVisible;
  in float vGlyph;
  in float vRotation;
  out vec4 outColor;
  float triangleMask(vec2 p) {
    float c = cos(vRotation), s = sin(vRotation);
    p = mat2(c, -s, s, c) * p;
    float edge = max(abs(p.x) * .8660254 + p.y * .5, -p.y) - .48;
    return 1.0 - smoothstep(-.10, .12, edge);
  }
  void main() {
    if (vVisible < .5) discard;
    vec2 p = (gl_PointCoord - .5) * 2.0;
    float r = length(p);
    float core = 1.0 - smoothstep(.16, .78, r);
    float halo = 1.0 - smoothstep(.28, 1.0, r);
    float circle = core * .78 + halo * .22;
    float triangle = triangleMask(p);
    float shard = step(.58, vGlyph);
    float mask = mix(circle, triangle, shard);
    float alpha = mask * vColor.a * mix(1.0, .82, shard);
    vec3 color = mix(vColor.rgb, vec3(1.0), core * .27 + shard * .08);
    outColor = vec4(color, alpha);
  }`;

  function compile(type, source) {
    const shader = gl.createShader(type);
    gl.shaderSource(shader, source);
    gl.compileShader(shader);
    if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) {
      console.warn('[Cosmic WebGL] Shader compile failed:', gl.getShaderInfoLog(shader));
      gl.deleteShader(shader);
      return null;
    }
    return shader;
  }
  const vs = compile(gl.VERTEX_SHADER, vertexSource);
  const fs = compile(gl.FRAGMENT_SHADER, fragmentSource);
  if (!vs || !fs) return;
  program = gl.createProgram();
  gl.attachShader(program, vs);
  gl.attachShader(program, fs);
  gl.linkProgram(program);
  if (!gl.getProgramParameter(program, gl.LINK_STATUS)) {
    console.warn('[Cosmic WebGL] Program link failed:', gl.getProgramInfoLog(program));
    return;
  }
  gl.deleteShader(vs);
  gl.deleteShader(fs);
  gl.useProgram(program);

  const attribs = ['aFromPosition','aToPosition','aP0','aP1','aP2','aP3','aP4','aP5'];
  const locations = Object.fromEntries(attribs.map((name) => [name, gl.getAttribLocation(program, name)]));
  const uniforms = {};
  [
    'uResolution','uCenter','uBase','uPointer','uPointerActive','uDpr','uTime','uBlend','uHeroAmount',
    'uFromHero','uToHero','uMobile','uReduced','uProjectedShadowY','uPaletteFrom[0]','uPaletteTo[0]'
  ].forEach((name) => { uniforms[name] = gl.getUniformLocation(program, name); });

  const createBuffer = (data, location, size, usage = gl.STATIC_DRAW) => {
    const buffer = gl.createBuffer();
    gl.bindBuffer(gl.ARRAY_BUFFER, buffer);
    gl.bufferData(gl.ARRAY_BUFFER, data, usage);
    gl.enableVertexAttribArray(location);
    gl.vertexAttribPointer(location, size, gl.FLOAT, false, 0, 0);
    return buffer;
  };

  const frameCenters = [
    [-1.28, -.34, .20], [-.96, .68, .155], [-.12, -.83, .17],
    [1.22, -.48, .235], [1.12, .72, .155], [.42, .88, .13]
  ];
  function dottedFramePosition(index, sceneIndex = 0) {
    const group = Math.floor(index / 72);
    const point = index % 72;
    const edge = Math.floor(point / 24);
    const t = (point % 24) / 23;
    const vertices = [[-.5, -.31], [.5, -.31], [0, .54]];
    const a = vertices[edge], b = vertices[(edge + 1) % 3];
    const center = frameCenters[group % frameCenters.length];
    const scale = center[2] * (1 + .035 * Math.sin(sceneIndex * .9 + group));
    const rotation = sceneIndex * .035 + group * .11;
    const lx = (a[0] + (b[0] - a[0]) * t) * scale;
    const ly = (a[1] + (b[1] - a[1]) * t) * scale * 1.8;
    const c = Math.cos(rotation), sn = Math.sin(rotation);
    return [center[0] + lx * c - ly * sn, center[1] + lx * sn + ly * c, -.18 + group * .06];
  }

  function makePoint(index, total) {
    const phase = rand(0, TAU);
    const phase2 = rand(0, TAU);
    const angle = rand(0, TAU);
    const radial = Math.sqrt(Math.random());
    const u = rand(-1.62, 1.62);
    const layer = Math.floor(rand(0, 8));
    const lane = (layer - 3.5) / 3.5;
    const tint = Math.random();
    const frameGroups = total < 2000 ? 3 : (total < 5000 ? 4 : 6);
    const frameParticle = index < frameGroups * 72;
    const size = frameParticle ? rand(1.02, 1.52) : rand(.62, 1.58);
    const speed = rand(.48, 1.28);
    const starX = rand(-2.05, 2.05), starY = rand(-1.42, 1.42), starDepth = rand(-.72, .72);
    const heroType = Math.random();
    const heroAngle = rand(0, TAU);
    const heroSpeed = rand(.42, 1.08) * (index % 2 ? 1 : -1);
    const heroFlicker = rand(.65, 1.35);
    const nebulaArm = Math.floor(rand(0, 4));
    const nebulaTwist = rand(.68, 1.38);
    const transitionPhase = rand(0, TAU), transitionArc = rand(.62, 1.42);
    const glyph = Math.random();
    const cloudRadial = Math.pow(Math.random(), 1.22);
    let actualTint = tint;
    if (heroType < .44) actualTint = .34 + radial * .56;
    else if (heroType < .70) actualTint = .43 + Math.random() * .20;
    else if (heroType < .81) actualTint = .38 + Math.random() * .30;
    else if (heroType < .965) actualTint = .44 + radial * .42;
    else if (heroType < .995) actualTint = .66 + radial * .28;
    const p = layer * .57, q = layer * 1.03 + .58, n = radial, a = angle;
    const positions = {};
    const nebulaRadius = .055 + cloudRadial * 1.23;
    const nebulaAngle = a + nebulaArm * (Math.PI * .5) + (1 - cloudRadial) * nebulaTwist * 2.15;
    const nebulaFold = .052 * Math.sin(nebulaAngle * 3.4 + p) + .031 * Math.cos(nebulaAngle * 7.1 + q);
    positions.about = [Math.cos(nebulaAngle) * (nebulaRadius + nebulaFold) * 1.16 + lane * .025, Math.sin(nebulaAngle) * (nebulaRadius + nebulaFold) * .72 + lane * .060 + .035 * Math.sin(a * 2.1 + p), lane * .28 + .13 * Math.sin(nebulaAngle * 1.6 + phase) + nebulaFold];
    const journeyA = a + lane * .72 + (1 - cloudRadial) * 4.25 + u * .14, journeyR = .10 + cloudRadial * 1.12;
    positions.journey = [Math.cos(journeyA) * journeyR * 1.16, Math.sin(journeyA) * journeyR * .69 + lane * .11, .43 * Math.sin(journeyA * 2.2 + p) + .13 * Math.cos(journeyA * 4 + q)];
    const portalA = a + u * .16 + .10 * Math.sin(p);
    const portalTube = .08 + cloudRadial * .19;
    const portalMajor = .70 + .055 * Math.sin(p * 1.7);
    positions.projects = [Math.cos(portalA) * (portalMajor + Math.cos(q * 2.1) * portalTube) * 1.12, Math.sin(portalA) * (portalMajor + Math.cos(q * 2.1) * portalTube) * .76, Math.sin(q * 2.1) * portalTube + .12 * Math.sin(portalA * 3 + q)];
    const cluster = Math.floor(actualTint * 5) % 5, clusterA = cluster * (TAU / 5) + .24 * Math.sin(a), clusterR = .35 + (cluster % 2) * .12, clusterSpread = .17 + (layer % 3) * .035;
    positions.skills = [Math.cos(clusterA) * clusterR + Math.cos(a * 2 + p) * clusterSpread, Math.sin(clusterA) * clusterR * .62 + Math.sin(a * 2 + q) * clusterSpread, lane * .37 + (Math.random() - .5) * .24];
    const orbitA = a + layer * .19, orbitR = .30 + n * .76;
    positions.focus = [Math.cos(orbitA) * orbitR * 1.08, Math.sin(orbitA) * orbitR * (.32 + (layer % 3) * .18), .31 * Math.sin(orbitA * 2 + p) + lane * .13];
    const face = layer % 4, crystalY = (face < 2 ? 1 : -1) * (.14 + n * .82), crystalAngle = a + face * Math.PI / 2, crystalWidth = (1 - n) * .78 + .08;
    positions.education = [Math.cos(crystalAngle) * crystalWidth * (1 - Math.abs(crystalY) * .55), crystalY, Math.sin(crystalAngle) * crystalWidth * .66 + (face % 2 ? .08 : -.08)];
    const processA = a + u * 2.35 + q * .08, processR = .18 + n * .62;
    positions.process = [Math.cos(processA) * processR * 1.03, Math.sin(processA) * processR * .74 + u * .12, u * .54];
    const torusMajor = .67 + .045 * Math.sin(p), torusMinor = .11 + n * .13, torusA = a + .10 * Math.sin(p + n * 4), torusB = n * TAU + p;
    positions.achievements = [Math.cos(torusA) * (torusMajor + Math.cos(torusB) * torusMinor), Math.sin(torusA) * (torusMajor + Math.cos(torusB) * torusMinor) * .58, Math.sin(torusB) * torusMinor + .12 * Math.sin(torusA * 3 + q)];
    const planetR = .22 + n * 1.04, planetA = a + lane * .20;
    positions.vision = [Math.cos(planetA) * planetR, Math.sin(planetA) * planetR * .34 + lane * .045, .15 * Math.sin(planetA * 2 + p) + lane * .11];
    const closingR = .16 + n * .96, closingA = a + (1 - n) * 2.4 + lane * .18;
    positions.closing = [Math.cos(closingA) * closingR * 1.10, Math.sin(closingA) * closingR * .78, lane * .31 + .12 * Math.sin(closingA * 2 + q)];
    if (frameParticle) {
      const sceneOrder = ['hero','about','journey','projects','skills','focus','education','process','achievements','vision','closing'];
      sceneOrder.forEach((sceneName, sceneIndex) => {
        const framePos = dottedFramePosition(index, sceneIndex);
        positions[sceneName] = framePos;
      });
    }
    return {
      positions,
      p0: [phase, phase2, angle, radial],
      p1: [u, lane, layer, actualTint],
      p2: [size, speed, heroType, heroAngle],
      p3: [heroSpeed, heroFlicker, starX, starY],
      p4: [starDepth, index % tier.glowEvery === 0 ? 1 : 0, frameParticle ? Math.floor(index / 72) : nebulaArm, nebulaTwist],
      p5: [transitionPhase, transitionArc, glyph, frameParticle ? 1 : 0]
    };
  }

  function scenePalette(scene) { return palette[scene] || palette.hero; }
  function uploadPositions() {
    if (!buffers || !particles.length) return;
    const from = new Float32Array(count * 3), to = new Float32Array(count * 3);
    for (let i = 0; i < count; i++) {
      const pa = particles[i].positions[fromScene] || particles[i].positions.closing;
      const pb = particles[i].positions[targetScene] || particles[i].positions.closing;
      from.set(pa, i * 3);
      to.set(pb, i * 3);
    }
    gl.bindBuffer(gl.ARRAY_BUFFER, buffers.from);
    gl.bufferData(gl.ARRAY_BUFFER, from, gl.DYNAMIC_DRAW);
    gl.bindBuffer(gl.ARRAY_BUFFER, buffers.to);
    gl.bufferData(gl.ARRAY_BUFFER, to, gl.DYNAMIC_DRAW);
    const fromPalette = scenePalette(fromScene).flat().map((v) => v / 255);
    const toPalette = scenePalette(targetScene).flat().map((v) => v / 255);
    gl.uniform3fv(uniforms['uPaletteFrom[0]'], fromPalette);
    gl.uniform3fv(uniforms['uPaletteTo[0]'], toPalette);
  }

  function buildGeometry() {
    mobile = innerWidth < 720 || coarse;
    count = mobile ? tier.mobile : tier.desktop;
    particles = Array.from({ length: count }, (_, index) => makePoint(index, count));
    const createAttr = (key, size, location) => {
      const data = new Float32Array(count * size);
      particles.forEach((point, i) => data.set(point[key], i * size));
      return createBuffer(data, location, size);
    };
    buffers = {
      from: createBuffer(new Float32Array(count * 3), locations.aFromPosition, 3, gl.DYNAMIC_DRAW),
      to: createBuffer(new Float32Array(count * 3), locations.aToPosition, 3, gl.DYNAMIC_DRAW),
      p0: createAttr('p0', 4, locations.aP0),
      p1: createAttr('p1', 4, locations.aP1),
      p2: createAttr('p2', 4, locations.aP2),
      p3: createAttr('p3', 4, locations.aP3),
      p4: createAttr('p4', 4, locations.aP4),
      p5: createAttr('p5', 4, locations.aP5)
    };
    uploadPositions();
    canvas.dataset.qualityTier = tier.name;
    canvas.dataset.targetPointCount = String(count);
  }

  function updateHeroBox() {
    if (!heroAnchor) { heroBox = null; return; }
    const r = heroAnchor.getBoundingClientRect();
    heroBox = { x: r.left, y: r.top, width: r.width, height: r.height };
  }

  function setScene(scene) {
    if (!sceneNames.includes(scene) || scene === targetScene) return;
    fromScene = targetScene;
    targetScene = scene;
    sceneBlend = 0;
    sceneBlendStart = performance.now();
    uploadPositions();
    if (reducedMotion && pageVisible) render(performance.now());
  }

  function resize() {
    width = Math.max(1, innerWidth);
    height = Math.max(1, innerHeight);
    mobile = width < 720 || coarse;
    const maxDpr = mobile ? tier.mobileDpr : tier.dpr;
    dpr = Math.min(devicePixelRatio || 1, maxDpr);
    canvas.width = Math.max(1, Math.round(width * dpr));
    canvas.height = Math.max(1, Math.round(height * dpr));
    canvas.style.width = `${width}px`;
    canvas.style.height = `${height}px`;
    gl.viewport(0, 0, canvas.width, canvas.height);
    gl.uniform2f(uniforms.uResolution, width, height);
    gl.uniform1f(uniforms.uDpr, dpr);
    gl.uniform1f(uniforms.uMobile, mobile ? 1 : 0);
    updateHeroBox();
    if (particles.length && count !== (mobile ? tier.mobile : tier.desktop)) buildGeometry();
  }

  function updateTier(next) {
    const index = clamp(next, 0, maxTier);
    if (index === tierIndex) return;
    tierIndex = index;
    tier = tiers[tierIndex];
    buildGeometry();
    resize();
    overloaded = 0;
    smoothFrames = 0;
  }

  function render(timestamp) {
    const delta = lastRender ? timestamp - lastRender : 16.7;
    lastRender = timestamp;
    avgFrame = avgFrame * .88 + delta * .12;
    const targetInterval = 1000 / tier.fps;
    if (!reducedMotion && delta > targetInterval * 1.42) {
      overloaded++;
      smoothFrames = 0;
    } else {
      overloaded = Math.max(0, overloaded - 1);
      if (delta < targetInterval * 1.16) smoothFrames++;
      else smoothFrames = Math.max(0, smoothFrames - 1);
    }
    if (overloaded > 18 && tierIndex > 0) updateTier(tierIndex - 1);
    if (smoothFrames > 900 && tierIndex < maxTier && timestamp - lastUpgradeCheck > 18000) {
      lastUpgradeCheck = timestamp;
      updateTier(tierIndex + 1);
    }

    const elapsed = sceneBlend >= 1 ? 1 : clamp((timestamp - sceneBlendStart) / 1250, 0, 1);
    sceneBlend = elapsed * elapsed * (3 - 2 * elapsed);
    const heroAmount = targetScene === 'hero' ? sceneBlend : (fromScene === 'hero' ? 1 - sceneBlend : 0);
    const wideX = Math.min(width * .52, height * .90, 690);
    const wideY = Math.min(height * .44, width * .32, 360);
    const anchor = heroBox || { x: width * .50, y: height * .30, width: width * .48, height: height * .46 };
    const heroX = Math.min(anchor.width * (mobile ? .64 : .54), anchor.height * (mobile ? .92 : .76), mobile ? 270 : 590);
    const heroY = Math.min(anchor.height * (mobile ? .72 : .56), height * (mobile ? .29 : .43), mobile ? 230 : 390);
    const baseX = mix(wideX, heroX, heroAmount);
    const baseY = mix(wideY, heroY, heroAmount);
    const centerX = mix(width * .43, anchor.x + anchor.width * .5, heroAmount);
    const centerY = mix(height * .49, anchor.y + anchor.height * .5, heroAmount);
    pointer.x = mix(pointer.x, pointer.tx, .30);
    pointer.y = mix(pointer.y, pointer.ty, .30);
    gl.useProgram(program);
    gl.uniform2f(uniforms.uCenter, centerX + (pointerActive ? (pointer.x / width - .5) * 4 : 0), centerY + (pointerActive ? (pointer.y / height - .5) * 3 : 0));
    gl.uniform2f(uniforms.uBase, baseX, baseY);
    gl.uniform2f(uniforms.uPointer, pointer.x, pointer.y);
    gl.uniform1f(uniforms.uPointerActive, pointerActive ? 1 : 0);
    gl.uniform1f(uniforms.uTime, timestamp * .00031 * (reducedMotion ? .0 : 1));
    gl.uniform1f(uniforms.uBlend, sceneBlend);
    gl.uniform1f(uniforms.uHeroAmount, heroAmount);
    gl.uniform1f(uniforms.uFromHero, fromScene === 'hero' ? 1 : 0);
    gl.uniform1f(uniforms.uToHero, targetScene === 'hero' ? 1 : 0);
    gl.uniform1f(uniforms.uReduced, reducedMotion ? 1 : 0);
    gl.uniform1f(uniforms.uProjectedShadowY, .365 * (baseX / Math.max(1, baseY)));
    gl.clearColor(0, 0, 0, 0);
    gl.clear(gl.COLOR_BUFFER_BIT);
    gl.drawArrays(gl.POINTS, 0, count);
  }

  function frame(timestamp) {
    if (!running || !pageVisible) return;
    if (reducedMotion) { render(timestamp); stop(); return; }
    const interval = 1000 / tier.fps;
    if (!lastRender || timestamp - lastRender >= interval * .92) render(timestamp);
    raf = requestAnimationFrame(frame);
  }
  function start() {
    if (running || !pageVisible) return;
    if (reducedMotion) { render(performance.now()); return; }
    running = true;
    raf = requestAnimationFrame(frame);
  }
  function stop() {
    running = false;
    if (raf) cancelAnimationFrame(raf);
    raf = 0;
  }

  const initialPoints = tier.desktop;
  buildGeometry();
  resize();
  gl.enable(gl.BLEND);
  gl.blendFunc(gl.SRC_ALPHA, gl.ONE);
  gl.disable(gl.DEPTH_TEST);
  gl.disable(gl.CULL_FACE);
  gl.uniform3fv(uniforms['uPaletteFrom[0]'], scenePalette('hero').flat().map((v) => v / 255));
  gl.uniform3fv(uniforms['uPaletteTo[0]'], scenePalette('hero').flat().map((v) => v / 255));
  document.body.classList.add('cosmic-webgl-ready');
  document.body.dataset.cosmicRenderer = 'webgl2';
  canvas.dataset.qualityTier = tier.name;
  canvas.dataset.targetPointCount = String(count);
  window.__COSMIC_WEBGL_ACTIVE = true;

  // Observe the chapter crossing the viewport centre instead of measuring every section on every frame.
  if ('IntersectionObserver' in window) {
    const sceneObserver = new IntersectionObserver((entries) => {
      const selected = entries.filter((entry) => entry.isIntersecting)
        .sort((a, b) => b.intersectionRatio - a.intersectionRatio)[0];
      if (selected) setScene(selected.target.dataset.scene || 'hero');
    }, { rootMargin: '-46% 0px -46% 0px', threshold: [0, .15, .35, .6] });
    sections.forEach((section) => sceneObserver.observe(section));
  }
  let scrollRaf = 0;
  window.addEventListener('scroll', () => {
    if (scrollRaf) return;
    scrollRaf = requestAnimationFrame(() => {
      scrollRaf = 0;
      if (heroBox && targetScene === 'hero') updateHeroBox();
    });
  }, { passive: true });
  window.addEventListener('resize', () => {
    if (resizeRaf) cancelAnimationFrame(resizeRaf);
    resizeRaf = requestAnimationFrame(() => { resizeRaf = 0; resize(); });
  }, { passive: true });
  window.addEventListener('pointermove', (event) => {
    if (event.pointerType === 'touch') return;
    pointer.tx = event.clientX;
    pointer.ty = event.clientY;
    pointerActive = true;
  }, { passive: true });
  window.addEventListener('pointerleave', () => { pointerActive = false; }, { passive: true });
  document.addEventListener('visibilitychange', () => {
    pageVisible = !document.hidden;
    if (pageVisible) { lastRender = 0; start(); }
    else stop();
  });
  reduceQuery.addEventListener?.('change', (event) => {
    reducedMotion = event.matches;
    lastRender = 0;
    if (reducedMotion) { stop(); render(performance.now()); }
    else start();
  });
  canvas.addEventListener('webglcontextlost', (event) => {
    event.preventDefault();
    window.__COSMIC_WEBGL_ACTIVE = false;
    document.body.classList.remove('cosmic-webgl-ready');
    document.body.classList.add('cosmic-2d-fallback');
  });
  start();
  window.__COSMIC_ENGINE = { renderer: 'webgl2', gpu: rendererName || 'WebGL2', get quality() { return tier.name; }, get points() { return count; }, get avgFrameMs() { return avgFrame; } };
})();
