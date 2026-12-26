---
layout: default
title: Will Jump
description: Willem (Will) Jump is a PhD student in theoretical computer science at the University of Birmingham, working on probability, computation and category theory.
---

<h1 class="section">Blog Posts</h1>

<ul class="post-list">
{% for post in site.posts %}
  <li><time datetime="{{ post.date | date_to_xmlschema }}">{{ post.date | date: "%d %b %Y" }}</time> <a href="{{ post.url | relative_url }}">{{ post.title }}</a></li>
{% endfor %}
</ul>

<h2 class="section">AI-Generated</h2>

<p>Everything in this section was written and coded by Claude, an AI model, and not by me: two interactive train maps of what a subject is used for, a puzzle game about string diagrams, and a game of Pong where nobody can see the ball.</p>

<ul class="post-list">
  <li><time datetime="2026-12-26">26 Dec 2026</time> <a href="{{ '/pong/' | relative_url }}">Cloud Pong: play without seeing the ball</a></li>
  <li><time datetime="2026-12-26">26 Dec 2026</time> <a href="{{ '/probability-map/' | relative_url }}">What probability theory is for</a></li>
  <li><time datetime="2026-12-26">26 Dec 2026</time> <a href="{{ '/track-b-map/' | relative_url }}">What Track B theoretical computer science is for</a></li>
  <li><time datetime="2026-12-15">15 Dec 2026</time> <a href="{{ '/zigzag/' | relative_url }}">Zigzag: prove category theory by pulling strings</a></li>
</ul>
