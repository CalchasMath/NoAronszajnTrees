#!/usr/bin/env ruby
# frozen_string_literal: true

# Check the core submission fields, including the two human attribution lists.
# Adapted from the Palomar template (https://github.com/PalomarRegistry/PalomarTemplate, Apache License 2.0).
# Editorial review is still required to confirm the identities and their roles.

require "yaml"

PLACEHOLDER = /\A\s*TEMPLATE(?::|\z)/
REQUIRED = %w[project classification sources automation review].freeze

def placeholders(value, path = "$")
  case value
  when Hash then value.flat_map { |key, child| placeholders(child, "#{path}.#{key}") }
  when Array then value.each_with_index.flat_map { |child, index| placeholders(child, "#{path}[#{index}]") }
  when String then value.match?(PLACEHOLDER) ? [path] : []
  else []
  end
end

path = ARGV.fetch(0, "formalization.yaml")
begin
  text = File.binread(path).force_encoding(Encoding::UTF_8)
  abort "#{path} must be valid UTF-8" unless text.valid_encoding?
  document = YAML.safe_load(text, permitted_classes: [], permitted_symbols: [], aliases: false)
rescue Psych::Exception, SystemCallError => error
  abort "cannot read #{path}: #{error.message.lines.first&.strip}"
end
abort "#{path} must contain one mapping" unless document.is_a?(Hash)

problems = REQUIRED.reject { |key| document.key?(key) }.map { |key| "the section #{key} is missing" }
problems << "version must be v0.4" unless document["version"] == "v0.4"
problems << "project.license must be Apache-2.0, as in LICENSE" unless document.dig("project", "license") == "Apache-2.0"
name = document.dig("project", "name")
problems << "project.name must be text of at most 300 characters" unless name.is_a?(String) && (1..300).cover?(name.strip.length)
description = document.dig("project", "description")
unless description.is_a?(String) && (1..10_000).cover?(description.strip.length)
  problems << "project.description must be text of at most 10,000 characters"
end
%w[authors responsible_maintainers].each do |key|
  entries = document.dig("project", key)
  unless entries.is_a?(Array) && !entries.empty? && entries.all? { |entry| entry.is_a?(String) && !entry.strip.empty? }
    problems << "project.#{key} needs a nonempty list of human names"
  end
end
problems.concat(placeholders(document).map { |item| "placeholder left at #{item}" })
abort "#{path}:\n#{problems.map { |item| "  #{item}" }.join("\n")}" unless problems.empty?
puts "#{path}: no problem found"
